#!/usr/bin/env python3
"""Negative controls for the pinned external RH native admission boundary.

No external original proof or native Lean is bundled here. These tests
only enforce that spoofed compiler versions cannot be admitted and
that a missing source checkout fails closed.
"""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check_alpoge_rh_original_native_admission.py")
spec = importlib.util.spec_from_file_location("rh_admission", SCRIPT)
assert spec is not None and spec.loader is not None
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class TestOriginalRHAdmissionNegativeControls(unittest.TestCase):
    def test_exact_version(self):
        self.assertTrue(module.native_lean_version_is_pinned(
            "Lean (version 4.33.1, release)\n"))

    def test_wrong_or_forged_version(self):
        for version in ["4.33.0", "4.33.10", "4.34.1", "5.33.1"]:
            self.assertFalse(module.native_lean_version_is_pinned(
                f"Lean (version {version}, release)\n"))
        self.assertFalse(module.native_lean_version_is_pinned(
            "Lean (version 4.33.1, release)\n"
            "Lean (version 4.33.10, release)\n"))
        self.assertFalse(module.native_lean_version_is_pinned(
            "WARNING: using unpinned build\n"
            "Lean (version 4.33.1, release)\n"))
        self.assertFalse(module.native_lean_version_is_pinned(
            "Lean (version 4.33.1.1, release)\n"))

    def test_absent_original_source_is_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            command = [sys.executable, str(SCRIPT),
                "--external-root", str(root),
                "--main-sha256", "0"*64,
                "--expected-git-head", "0"*40,
                "--tree-manifest", str(root/"missing.json")]
            result = subprocess.run(command, capture_output=True, text=True,
                                    timeout=30, check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("FAIL:", result.stdout + result.stderr)

    def test_bad_pins_are_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            subprocess.run(["git", "init", "-q", str(root)], check=True,
                           capture_output=True)
            command = [sys.executable, str(SCRIPT),
                "--external-root", str(root),
                "--main-sha256", "not-a-sha",
                "--expected-git-head", "not-a-head",
                "--tree-manifest", str(root/"manifest.json")]
            result = subprocess.run(command, capture_output=True, text=True,
                                    timeout=30, check=False)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("FAIL:", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
