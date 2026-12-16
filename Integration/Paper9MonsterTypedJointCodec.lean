import Mathlib

/-! SOURCE-WRITTEN / KERNEL PENDING.
Literal integer codec for the finite Monster supersingular divisor atlas.
Coefficients are from the exact Python/SymPy replay of
check_paper9_monster_typed_joint_codec.py, blob 023dee03f85fac5532a656b87773a719621d45f4.
These theorems prove reconstruction for the literal arithmetic matrices,
not supersingular moduli recognition or an equivalence with ternary sectors.
Each observation is mass followed by the full images at the marked levels.
Classical modular polynomials and Legendre enumeration are external inputs.
-/

namespace Integration.Paper9MonsterTypedJointCodec

-- p = 2; j = [0]; levels = []
def observe2 (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![x 0]

def recover2 (y : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![y 0]

theorem readback2 (x : Fin 1 → ℤ) :
    recover2 (observe2 x) = x := by
  funext i
  fin_cases i <;> simp [recover2, observe2] <;> ring

-- p = 3; j = [0]; levels = []
def observe3 (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![x 0]

def recover3 (y : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![y 0]

theorem readback3 (x : Fin 1 → ℤ) :
    recover3 (observe3 x) = x := by
  funext i
  fin_cases i <;> simp [recover3, observe3] <;> ring

-- p = 5; j = [0]; levels = []
def observe5 (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![x 0]

def recover5 (y : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![y 0]

theorem readback5 (x : Fin 1 → ℤ) :
    recover5 (observe5 x) = x := by
  funext i
  fin_cases i <;> simp [recover5, observe5] <;> ring

-- p = 7; j = [6]; levels = []
def observe7 (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![x 0]

def recover7 (y : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![y 0]

theorem readback7 (x : Fin 1 → ℤ) :
    recover7 (observe7 x) = x := by
  funext i
  fin_cases i <;> simp [recover7, observe7] <;> ring

-- p = 11; j = [0,1]; levels = [3]
def observe11 (x : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1,
    x 0 + (2 : ℤ) * x 1,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 1]

def recover11 (y : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![(-2 : ℤ) * y 0 + y 2,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2]

theorem readback11 (x : Fin 2 → ℤ) :
    recover11 (observe11 x) = x := by
  funext i
  fin_cases i <;> simp [recover11, observe11] <;> ring

-- p = 13; j = [5]; levels = []
def observe13 (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![x 0]

def recover13 (y : Fin 1 → ℤ) : Fin 1 → ℤ :=
  ![y 0]

theorem readback13 (x : Fin 1 → ℤ) :
    recover13 (observe13 x) = x := by
  funext i
  fin_cases i <;> simp [recover13, observe13] <;> ring

-- p = 17; j = [0,8]; levels = [2]
def observe17 (x : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1,
    x 1,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 1]

def recover17 (y : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![(-2 : ℤ) * y 0 + y 2,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2]

theorem readback17 (x : Fin 2 → ℤ) :
    recover17 (observe17 x) = x := by
  funext i
  fin_cases i <;> simp [recover17, observe17] <;> ring

-- p = 19; j = [7,18]; levels = [7]
def observe19 (x : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1,
    (5 : ℤ) * x 0 + (6 : ℤ) * x 1,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 1]

def recover19 (y : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![(-2 : ℤ) * y 0 + y 2,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2]

theorem readback19 (x : Fin 2 → ℤ) :
    recover19 (observe19 x) = x := by
  funext i
  fin_cases i <;> simp [recover19, observe19] <;> ring

-- p = 23; j = [0,3,19]; levels = [2]
def observe23 (x : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2,
    x 2,
    x 1 + x 2,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 1 + x 2]

def recover23 (y : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![y 0 + (-1 : ℤ) * y 2,
    (-3 : ℤ) * y 0 + (2 : ℤ) * y 2 + y 3,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3]

theorem readback23 (x : Fin 3 → ℤ) :
    recover23 (observe23 x) = x := by
  funext i
  fin_cases i <;> simp [recover23, observe23] <;> ring

-- p = 29; j = [0,2,25]; levels = [2]
def observe29 (x : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2,
    x 1,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 2,
    (2 : ℤ) * x 1 + x 2]

def recover29 (y : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![(4 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-2 : ℤ) * y 3,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3,
    (-6 : ℤ) * y 0 + (2 : ℤ) * y 2 + (3 : ℤ) * y 3]

theorem readback29 (x : Fin 3 → ℤ) :
    recover29 (observe29 x) = x := by
  funext i
  fin_cases i <;> simp [recover29, observe29] <;> ring

-- p = 31; j = [2,4,23]; levels = [2]
def observe31 (x : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2,
    x 0 + x 1 + (2 : ℤ) * x 2,
    x 0 + (2 : ℤ) * x 1,
    x 0 + x 2]

def recover31 (y : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![(-2 : ℤ) * y 0 + y 2 + (2 : ℤ) * y 3,
    y 0 + (-1 : ℤ) * y 3,
    (2 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3]

theorem readback31 (x : Fin 3 → ℤ) :
    recover31 (observe31 x) = x := by
  funext i
  fin_cases i <;> simp [recover31, observe31] <;> ring

-- p = 41; j = [0,3,28,32]; levels = [2]
def observe41 (x : Fin 4 → ℤ) : Fin 5 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3,
    x 1,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 3,
    (2 : ℤ) * x 2 + x 3,
    (2 : ℤ) * x 1 + x 2]

def recover41 (y : Fin 5 → ℤ) : Fin 4 → ℤ :=
  ![(-8 : ℤ) * y 0 + (3 : ℤ) * y 2 + (2 : ℤ) * y 3 + (4 : ℤ) * y 4,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3 + (-1 : ℤ) * y 4,
    (-6 : ℤ) * y 0 + (2 : ℤ) * y 2 + (2 : ℤ) * y 3 + (3 : ℤ) * y 4,
    (12 : ℤ) * y 0 + (-4 : ℤ) * y 2 + (-3 : ℤ) * y 3 + (-6 : ℤ) * y 4]

theorem readback41 (x : Fin 4 → ℤ) :
    recover41 (observe41 x) = x := by
  funext i
  fin_cases i <;> simp [recover41, observe41] <;> ring

-- p = 47; j = [0,9,10,36,44]; levels = [2]
def observe47 (x : Fin 5 → ℤ) : Fin 6 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3 + x 4,
    x 4,
    (2 : ℤ) * x 1 + x 2,
    x 1 + x 2 + x 4,
    x 3 + x 4,
    (3 : ℤ) * x 0 + x 2 + (2 : ℤ) * x 3]

def recover47 (y : Fin 6 → ℤ) : Fin 5 → ℤ :=
  ![(4 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-2 : ℤ) * y 3 + (-2 : ℤ) * y 4 + (-1 : ℤ) * y 5,
    (3 : ℤ) * y 0 + (-2 : ℤ) * y 3 + (-1 : ℤ) * y 4 + (-1 : ℤ) * y 5,
    (-6 : ℤ) * y 0 + y 2 + (4 : ℤ) * y 3 + (2 : ℤ) * y 4 + (2 : ℤ) * y 5,
    (-3 : ℤ) * y 0 + y 2 + y 3 + (2 : ℤ) * y 4 + y 5,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3 + (-1 : ℤ) * y 4 + (-1 : ℤ) * y 5]

theorem readback47 (x : Fin 5 → ℤ) :
    recover47 (observe47 x) = x := by
  funext i
  fin_cases i <;> simp [recover47, observe47] <;> ring

-- p = 59; j = [0,15,17,28,47,48]; levels = [3]
def observe59 (x : Fin 6 → ℤ) : Fin 7 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3 + x 4 + x 5,
    x 0 + x 5,
    x 1 + (2 : ℤ) * x 2 + (2 : ℤ) * x 3,
    x 1 + x 4,
    (2 : ℤ) * x 1 + x 4 + x 5,
    (2 : ℤ) * x 2 + x 3 + (2 : ℤ) * x 5,
    (3 : ℤ) * x 0 + x 3 + (2 : ℤ) * x 4]

def recover59 (y : Fin 7 → ℤ) : Fin 6 → ℤ :=
  ![(10 : ℤ) * y 0 + (-2 : ℤ) * y 2 + (-4 : ℤ) * y 4 + (-3 : ℤ) * y 5 + (-3 : ℤ) * y 6,
    (6 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-2 : ℤ) * y 4 + (-2 : ℤ) * y 5 + (-2 : ℤ) * y 6,
    (15 : ℤ) * y 0 + (-3 : ℤ) * y 2 + (2 : ℤ) * y 3 + (-7 : ℤ) * y 4 + (-4 : ℤ) * y 5 + (-5 : ℤ) * y 6,
    (-18 : ℤ) * y 0 + (4 : ℤ) * y 2 + (-2 : ℤ) * y 3 + (8 : ℤ) * y 4 + (5 : ℤ) * y 5 + (6 : ℤ) * y 6,
    (-6 : ℤ) * y 0 + y 2 + y 3 + (2 : ℤ) * y 4 + (2 : ℤ) * y 5 + (2 : ℤ) * y 6,
    (-6 : ℤ) * y 0 + y 2 + (-1 : ℤ) * y 3 + (3 : ℤ) * y 4 + (2 : ℤ) * y 5 + (2 : ℤ) * y 6]

theorem readback59 (x : Fin 6 → ℤ) :
    recover59 (observe59 x) = x := by
  funext i
  fin_cases i <;> simp [recover59, observe59] <;> ring

-- p = 71; j = [0,17,24,40,41,48,66]; levels = [2,5]
def observe71 (x : Fin 7 → ℤ) : Fin 15 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6,
    x 3,
    (2 : ℤ) * x 2 + x 3 + x 4,
    x 1 + x 2,
    (3 : ℤ) * x 0 + x 1 + x 5,
    x 1 + (2 : ℤ) * x 6,
    x 3 + x 5 + x 6,
    (2 : ℤ) * x 4 + x 5,
    (2 : ℤ) * x 2 + x 6,
    (3 : ℤ) * x 1 + (2 : ℤ) * x 3 + x 5,
    (3 : ℤ) * x 0 + (2 : ℤ) * x 2 + x 3,
    (2 : ℤ) * x 1 + (2 : ℤ) * x 2 + (2 : ℤ) * x 4 + x 5,
    (2 : ℤ) * x 3 + x 4 + (2 : ℤ) * x 5 + x 6,
    x 1 + x 3 + (2 : ℤ) * x 4 + (2 : ℤ) * x 6,
    (3 : ℤ) * x 0 + x 4 + (2 : ℤ) * x 5 + (2 : ℤ) * x 6]

def recover71 (y : Fin 15 → ℤ) : Fin 7 → ℤ :=
  ![(160 : ℤ) * y 0 + (-78 : ℤ) * y 2 + (-4 : ℤ) * y 3 + (-53 : ℤ) * y 4 + (-55 : ℤ) * y 5 + (-50 : ℤ) * y 6 + (-41 : ℤ) * y 7 + (-16 : ℤ) * y 9,
    (-438 : ℤ) * y 0 + (214 : ℤ) * y 2 + (10 : ℤ) * y 3 + (146 : ℤ) * y 4 + (151 : ℤ) * y 5 + (136 : ℤ) * y 6 + (112 : ℤ) * y 7 + (44 : ℤ) * y 9,
    (438 : ℤ) * y 0 + (-214 : ℤ) * y 2 + (-9 : ℤ) * y 3 + (-146 : ℤ) * y 4 + (-151 : ℤ) * y 5 + (-136 : ℤ) * y 6 + (-112 : ℤ) * y 7 + (-44 : ℤ) * y 9,
    (3 : ℤ) * y 0 + (-1 : ℤ) * y 2 + (-1 : ℤ) * y 3 + (-1 : ℤ) * y 4 + (-1 : ℤ) * y 5 + (-1 : ℤ) * y 6 + (-1 : ℤ) * y 7,
    (-159 : ℤ) * y 0 + (78 : ℤ) * y 2 + (3 : ℤ) * y 3 + (53 : ℤ) * y 4 + (55 : ℤ) * y 5 + (49 : ℤ) * y 6 + (41 : ℤ) * y 7 + (16 : ℤ) * y 9,
    (-42 : ℤ) * y 0 + (20 : ℤ) * y 2 + (2 : ℤ) * y 3 + (14 : ℤ) * y 4 + (14 : ℤ) * y 5 + (14 : ℤ) * y 6 + (11 : ℤ) * y 7 + (4 : ℤ) * y 9,
    (39 : ℤ) * y 0 + (-19 : ℤ) * y 2 + (-1 : ℤ) * y 3 + (-13 : ℤ) * y 4 + (-13 : ℤ) * y 5 + (-12 : ℤ) * y 6 + (-10 : ℤ) * y 7 + (-4 : ℤ) * y 9]

theorem readback71 (x : Fin 7 → ℤ) :
    recover71 (observe71 x) = x := by
  funext i
  fin_cases i <;> simp [recover71, observe71] <;> ring

inductive Stratum
  | p2
  | p3
  | p5
  | p7
  | p11
  | p13
  | p17
  | p19
  | p23
  | p29
  | p31
  | p41
  | p47
  | p59
  | p71
  deriving DecidableEq, Repr

def prime : Stratum → Nat
  | .p2 => 2
  | .p3 => 3
  | .p5 => 5
  | .p7 => 7
  | .p11 => 11
  | .p13 => 13
  | .p17 => 17
  | .p19 => 19
  | .p23 => 23
  | .p29 => 29
  | .p31 => 31
  | .p41 => 41
  | .p47 => 47
  | .p59 => 59
  | .p71 => 71

def jLabels : Stratum → List Nat
  | .p2 => [0]
  | .p3 => [0]
  | .p5 => [0]
  | .p7 => [6]
  | .p11 => [0, 1]
  | .p13 => [5]
  | .p17 => [0, 8]
  | .p19 => [7, 18]
  | .p23 => [0, 3, 19]
  | .p29 => [0, 2, 25]
  | .p31 => [2, 4, 23]
  | .p41 => [0, 3, 28, 32]
  | .p47 => [0, 9, 10, 36, 44]
  | .p59 => [0, 15, 17, 28, 47, 48]
  | .p71 => [0, 17, 24, 40, 41, 48, 66]

def levels : Stratum → List Nat
  | .p2 => []
  | .p3 => []
  | .p5 => []
  | .p7 => []
  | .p11 => [3]
  | .p13 => []
  | .p17 => [2]
  | .p19 => [7]
  | .p23 => [2]
  | .p29 => [2]
  | .p31 => [2]
  | .p41 => [2]
  | .p47 => [2]
  | .p59 => [3]
  | .p71 => [2, 5]

def dimension : Stratum → Nat
  | .p2 => 1
  | .p3 => 1
  | .p5 => 1
  | .p7 => 1
  | .p11 => 2
  | .p13 => 1
  | .p17 => 2
  | .p19 => 2
  | .p23 => 3
  | .p29 => 3
  | .p31 => 3
  | .p41 => 4
  | .p47 => 5
  | .p59 => 6
  | .p71 => 7

def observationDimension : Stratum → Nat
  | .p2 => 1
  | .p3 => 1
  | .p5 => 1
  | .p7 => 1
  | .p11 => 3
  | .p13 => 1
  | .p17 => 3
  | .p19 => 3
  | .p23 => 4
  | .p29 => 4
  | .p31 => 4
  | .p41 => 5
  | .p47 => 6
  | .p59 => 7
  | .p71 => 15

def encode : (s : Stratum) → (Fin (dimension s) → ℤ) → Fin (observationDimension s) → ℤ
  | .p2 => observe2
  | .p3 => observe3
  | .p5 => observe5
  | .p7 => observe7
  | .p11 => observe11
  | .p13 => observe13
  | .p17 => observe17
  | .p19 => observe19
  | .p23 => observe23
  | .p29 => observe29
  | .p31 => observe31
  | .p41 => observe41
  | .p47 => observe47
  | .p59 => observe59
  | .p71 => observe71

def decode : (s : Stratum) → (Fin (observationDimension s) → ℤ) → Fin (dimension s) → ℤ
  | .p2 => recover2
  | .p3 => recover3
  | .p5 => recover5
  | .p7 => recover7
  | .p11 => recover11
  | .p13 => recover13
  | .p17 => recover17
  | .p19 => recover19
  | .p23 => recover23
  | .p29 => recover29
  | .p31 => recover31
  | .p41 => recover41
  | .p47 => recover47
  | .p59 => recover59
  | .p71 => recover71

theorem readback (s : Stratum) (x : Fin (dimension s) → ℤ) :
    decode s (encode s x) = x := by
  cases s <;> simp [encode, decode, readback2, readback3, readback5, readback7, readback11, readback13, readback17, readback19, readback23, readback29, readback31, readback41, readback47, readback59, readback71]

theorem encode_injective (s : Stratum) : Function.Injective (encode s) := by
  intro a b h
  calc
    a = decode s (encode s a) := (readback s a).symm
    _ = decode s (encode s b) := congrArg (decode s) h
    _ = b := readback s b

theorem image_iff_readback (s : Stratum) (y : Fin (observationDimension s) → ℤ) :
    (∃ x, encode s x = y) ↔ encode s (decode s y) = y := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [readback]
  · intro h
    exact ⟨decode s y, h⟩

#print axioms readback
#print axioms image_iff_readback

end Integration.Paper9MonsterTypedJointCodec
