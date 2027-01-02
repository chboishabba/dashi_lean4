import Mathlib
import YangMills.LiteralSU3AdjacentSlicePartition
import YangMills.LiteralSU2LinkHalfGeometry

/-!
# Adjacent-slice finite-index reflection transport

This module reconstructs the four adjacent coordinate carriers from the
physical even-time reflection.  The source reflection is the existing
`fourDimensionalEvenTimeReflectLinkIndex`; the subtype maps below are the
DASHI transport layer, not source claims.

Source attribution: the reflection and its involution are reconstructed from
`YangMills/FourDimensionalFlatHaarReflectionIndex.lean`; the finite-index
cut arithmetic is reused from `YangMills/LiteralSU2LinkHalfGeometry.lean`;
the four adjacent subtype definitions are from
`YangMills/LiteralSU3AdjacentSlicePartition.lean`.
-/

namespace RequestProject.YangMills

open MeasureTheory

noncomputable def adjacentSU3Haar : Measure SU3Matrix :=
  ((compactGroupNativeHaar SU3Matrix : ProbabilityMeasure SU3Matrix) :
    Measure SU3Matrix)

def adjacentReflectionIndex (M : ℕ) [NeZero M] :
    FourDimensionalLinkIndex (2 * M) → FourDimensionalLinkIndex (2 * M) :=
  fourDimensionalEvenTimeReflectLinkIndex

theorem adjacentReflectionIndex_slice0
    (M : ℕ) [NeZero M] (p : FourDimensionalLinkIndex (2 * M))
    (hp : p.1 0 = 0 ∧ p.2 ≠ su2TimeDirection) :
    (adjacentReflectionIndex M p).1 0 = -1 ∧
      (adjacentReflectionIndex M p).2 ≠ su2TimeDirection := by
  refine ⟨?_, ?_⟩
  · rw [adjacentReflectionIndex, su2_reflected_spatial_link_time_coordinate
      M p.1 p.2 hp.2]
    simp [hp.1]
  · simpa [adjacentReflectionIndex] using hp.2

theorem adjacentReflectionIndex_slice1
    (M : ℕ) [NeZero M] (p : FourDimensionalLinkIndex (2 * M))
    (hp : p.1 0 = -1 ∧ p.2 ≠ su2TimeDirection) :
    (adjacentReflectionIndex M p).1 0 = 0 ∧
      (adjacentReflectionIndex M p).2 ≠ su2TimeDirection := by
  refine ⟨?_, ?_⟩
  · rw [adjacentReflectionIndex, su2_reflected_spatial_link_time_coordinate
      M p.1 p.2 hp.2]
    simp [hp.1]
  · simpa [adjacentReflectionIndex] using hp.2

theorem adjacentReflectionIndex_interior
    (M : ℕ) [NeZero M] (p : FourDimensionalLinkIndex (2 * M))
    (hp : p.1 0 = -1 ∧ p.2 = su2TimeDirection) :
    (adjacentReflectionIndex M p).1 0 = -1 ∧
      (adjacentReflectionIndex M p).2 = su2TimeDirection := by
  refine ⟨?_, ?_⟩
  · rw [adjacentReflectionIndex, su2_reflected_temporal_link_time_coordinate]
    simp [hp.1]
  · simpa [adjacentReflectionIndex] using hp.2

theorem adjacentReflectionIndex_slice0_to_slice1
    (M : ℕ) [NeZero M] (p : AdjacentSlice0Index (2 * M)) :
    AdjacentSlice1Index (2 * M) :=
  ⟨adjacentReflectionIndex M p.1, adjacentReflectionIndex_slice0 M p.1 p.2⟩

theorem adjacentReflectionIndex_slice1_to_slice0
    (M : ℕ) [NeZero M] (p : AdjacentSlice1Index (2 * M)) :
    AdjacentSlice0Index (2 * M) :=
  ⟨adjacentReflectionIndex M p.1, adjacentReflectionIndex_slice1 M p.1 p.2⟩

theorem adjacentReflectionIndex_interior_to_interior
    (M : ℕ) [NeZero M] (p : AdjacentInteriorIndex (2 * M)) :
    AdjacentInteriorIndex (2 * M) :=
  ⟨adjacentReflectionIndex M p.1, adjacentReflectionIndex_interior M p.1 p.2⟩

theorem adjacentReflectionIndex_exterior_to_exterior
    (M : ℕ) [NeZero M] (p : AdjacentExteriorIndex (2 * M)) :
    AdjacentExteriorIndex (2 * M) := by
  let q := adjacentReflectionIndex M p.1
  refine ⟨q, ?_⟩
  constructor
  · intro h
    apply p.2.1
    have h' := adjacentReflectionIndex_slice0 M q h
    simpa [q, adjacentReflectionIndex,
      four_dimensional_even_time_reflect_link_index_involutive p.1] using h'
  constructor
  · intro h
    apply p.2.2.1
    have h' := adjacentReflectionIndex_slice1 M q h
    simpa [q, adjacentReflectionIndex,
      four_dimensional_even_time_reflect_link_index_involutive p.1] using h'
  · intro h
    apply p.2.2.2
    have h' := adjacentReflectionIndex_interior M q h
    simpa [q, adjacentReflectionIndex,
      four_dimensional_even_time_reflect_link_index_involutive p.1] using h'

def adjacentSlice0ReflectEquiv (M : ℕ) [NeZero M] :
    AdjacentSlice0Index (2 * M) ≃ AdjacentSlice1Index (2 * M) where
  toFun := adjacentReflectionIndex_slice0_to_slice1 M
  invFun := adjacentReflectionIndex_slice1_to_slice0 M
  left_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1

def adjacentInteriorReflectEquiv (M : ℕ) [NeZero M] :
    AdjacentInteriorIndex (2 * M) ≃ AdjacentInteriorIndex (2 * M) where
  toFun := adjacentReflectionIndex_interior_to_interior M
  invFun := adjacentReflectionIndex_interior_to_interior M
  left_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1

def adjacentExteriorReflectEquiv (M : ℕ) [NeZero M] :
    AdjacentExteriorIndex (2 * M) ≃ AdjacentExteriorIndex (2 * M) where
  toFun := adjacentReflectionIndex_exterior_to_exterior M
  invFun := adjacentReflectionIndex_exterior_to_exterior M
  left_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1
  right_inv := by
    intro p
    apply Subtype.ext
    exact four_dimensional_even_time_reflect_link_index_involutive p.1

def adjacentSlice0ReflectField (M : ℕ) [NeZero M] :
    (AdjacentSlice0Index (2 * M) → SU3Matrix) →
      (AdjacentSlice1Index (2 * M) → SU3Matrix) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix)
    (adjacentSlice0ReflectEquiv M)

def adjacentSlice1ReflectField (M : ℕ) [NeZero M] :
    (AdjacentSlice1Index (2 * M) → SU3Matrix) →
      (AdjacentSlice0Index (2 * M) → SU3Matrix) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix)
    (adjacentSlice0ReflectEquiv M).symm

def adjacentInteriorReflectField (M : ℕ) [NeZero M] :
    (AdjacentInteriorIndex (2 * M) → SU3Matrix) →
      (AdjacentInteriorIndex (2 * M) → SU3Matrix) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix)
    (adjacentInteriorReflectEquiv M)

def adjacentExteriorReflectField (M : ℕ) [NeZero M] :
    (AdjacentExteriorIndex (2 * M) → SU3Matrix) →
      (AdjacentExteriorIndex (2 * M) → SU3Matrix) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU3Matrix)
    (adjacentExteriorReflectEquiv M)

theorem adjacentSlice0ReflectField_measurePreserving
    (M : ℕ) [NeZero M] :
    MeasurePreserving (adjacentSlice0ReflectField M)
      (Measure.pi (fun _ : AdjacentSlice0Index (2 * M) =>
        adjacentSU3Haar))
      (Measure.pi (fun _ : AdjacentSlice1Index (2 * M) =>
        adjacentSU3Haar)) := by
  exact measurePreserving_piCongrLeft (fun _ => rfl)
    (adjacentSlice0ReflectEquiv M)

theorem adjacentSlice1ReflectField_measurePreserving
    (M : ℕ) [NeZero M] :
    MeasurePreserving (adjacentSlice1ReflectField M)
      (Measure.pi (fun _ : AdjacentSlice1Index (2 * M) =>
        adjacentSU3Haar))
      (Measure.pi (fun _ : AdjacentSlice0Index (2 * M) =>
        adjacentSU3Haar)) := by
  exact measurePreserving_piCongrLeft (fun _ => rfl)
    (adjacentSlice0ReflectEquiv M).symm

theorem adjacentInteriorReflectField_measurePreserving
    (M : ℕ) [NeZero M] :
    MeasurePreserving (adjacentInteriorReflectField M)
      (Measure.pi (fun _ : AdjacentInteriorIndex (2 * M) =>
        adjacentSU3Haar))
      (Measure.pi (fun _ : AdjacentInteriorIndex (2 * M) =>
        adjacentSU3Haar)) := by
  exact measurePreserving_piCongrLeft (fun _ => rfl) (adjacentInteriorReflectEquiv M)

theorem adjacentExteriorReflectField_measurePreserving
    (M : ℕ) [NeZero M] :
    MeasurePreserving (adjacentExteriorReflectField M)
      (Measure.pi (fun _ : AdjacentExteriorIndex (2 * M) =>
        adjacentSU3Haar))
      (Measure.pi (fun _ : AdjacentExteriorIndex (2 * M) =>
        adjacentSU3Haar)) := by
  exact measurePreserving_piCongrLeft (fun _ => rfl) (adjacentExteriorReflectEquiv M)

end RequestProject.YangMills
