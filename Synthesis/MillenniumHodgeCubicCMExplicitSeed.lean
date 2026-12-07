import Mathlib

/-! Explicit full-rank CM seed in the cubic relative quadratic form.
The rational model is identified with the reported Dickson quadratic space
by Hasse–Minkowski in the controlling roadmap. This module retains the
actual signed skew matrix, determinant and finite reduction. It does not
assert an Agda/Lean formalization of the K3 period theorem or Buskin. -/

namespace DASHI.Hodge.CubicCM

open Matrix

def qdiag {F : Type*} [Field F] (theta : F) : Fin 6 → F :=
  ![theta, theta*(2-theta), -1, -(2-theta), -1, -(2-theta)]

def perturbation {F : Type*} [Field F] : Matrix (Fin 6) (Fin 6) F :=
  !![0,-1,-4,0,4,-6;
     1,0,-5,2,-5,-1;
     4,5,0,3,-6,2;
     0,-2,-3,0,-3,-6;
     -4,5,6,3,0,-5;
     6,1,-2,6,5,0]

def baseSkew {F : Type*} [Field F] (theta : F) :
    Matrix (Fin 6) (Fin 6) F :=
  !![0,-theta*(2-theta),0,0,0,0;
     theta*(2-theta),0,0,0,0,0;
     0,0,0,2*(2-theta),0,0;
     0,0,-2*(2-theta),0,0,0;
     0,0,0,0,0,3*(2-theta);
     0,0,0,0,-3*(2-theta),0]

def skewNumerator {F : Type*} [Field F] (theta : F) :
    Matrix (Fin 6) (Fin 6) F :=
  baseSkew theta + (130001 : F)⁻¹ • perturbation

def seed {F : Type*} [Field F] (theta : F) :
    Matrix (Fin 6) (Fin 6) F :=
  Matrix.diagonal (fun i => (qdiag theta i)⁻¹) * skewNumerator theta

theorem qdiag_det {F : Type*} [Field F] (theta : F) :
    (Matrix.diagonal (qdiag theta)).det = theta^2*(2-theta)^3 := by
  rw [Matrix.det_diagonal]
  simp [qdiag, Fin.prod_univ_succ]
  ring

theorem perturbation_skew {F : Type*} [Field F] :
    (perturbation : Matrix (Fin 6) (Fin 6) F).transpose = -perturbation := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [perturbation]

theorem baseSkew_skew {F : Type*} [Field F] (theta : F) :
    (baseSkew theta).transpose = -baseSkew theta := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseSkew]

theorem seed_is_skew {F : Type*} [Field F] (theta : F)
    (ht : theta ≠ 0) (hp : 2-theta ≠ 0) :
    (seed theta).transpose * Matrix.diagonal (qdiag theta) +
      Matrix.diagonal (qdiag theta) * seed theta = 0 := by
  have hq : ∀ i, qdiag theta i ≠ 0 := by
    intro i
    fin_cases i <;> simp [qdiag, ht, hp]
  have hleft : Matrix.diagonal (qdiag theta) *
      Matrix.diagonal (fun i => (qdiag theta i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hq]
  have hright : Matrix.diagonal (fun i => (qdiag theta i)⁻¹) *
      Matrix.diagonal (qdiag theta) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hq]
  have hS : (skewNumerator theta).transpose = -skewNumerator theta := by
    simp [skewNumerator, baseSkew_skew, perturbation_skew]
  unfold seed
  rw [Matrix.transpose_mul, Matrix.transpose_diagonal, hS,
    Matrix.mul_assoc, hright, mul_one, ← Matrix.mul_assoc, hleft, one_mul]
  simp

/-- Exact reduction at theta=7 in the residue field of characteristic 13. -/
def seedMod13 : Matrix (Fin 6) (Fin 6) (ZMod 13) :=
  !![0,3,5,0,8,1;
     11,0,2,7,2,3;
     9,8,0,7,6,11;
     0,10,4,0,2,4;
     4,8,7,10,0,7;
     9,8,10,9,4,0]

theorem seed_reduction_mod13 : seed (7 : ZMod 13) = seedMod13 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [seed, seedMod13, qdiag, skewNumerator, baseSkew,
      perturbation, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Uniform perturbation certificate used in the three real embeddings. -/
theorem perturbation_size : (69 / 130001 : ℚ) < 1 / 1000 := by norm_num


/-- Multiplication by theta on (1,theta,theta²), and its actual
rational trace Gram matrix. -/
def thetaMultiplication : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,0,1;1,0,2;0,1,-1]

def traceGram : Matrix (Fin 3) (Fin 3) ℚ :=
  !![3,-1,5;-1,5,-4;5,-4,13]

def traceDual : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1,-1/7,-3/7;-1/7,2/7,1/7;-3/7,1/7,2/7]

theorem traceGram_dual :
    traceGram * traceDual = 1 ∧ traceDual * traceGram = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [traceGram, traceDual, Matrix.mul_apply, Fin.sum_univ_succ]

theorem thetaMultiplication_cubic :
    thetaMultiplication ^ 3 + thetaMultiplication ^ 2 -
      2 • thetaMultiplication - 1 = 0 := by
  decide

def pf4 {F : Type*} [CommRing F] (M : Matrix (Fin 6) (Fin 6) F)
    (i j k l : Fin 6) : F :=
  M i j * M k l - M i k * M j l + M i l * M j k

def pf6 {F : Type*} [CommRing F] (M : Matrix (Fin 6) (Fin 6) F) : F :=
  M 0 1 * pf4 M 2 3 4 5 -
  M 0 2 * pf4 M 1 3 4 5 +
  M 0 3 * pf4 M 1 2 4 5 -
  M 0 4 * pf4 M 1 2 3 5 +
  M 0 5 * pf4 M 1 2 3 4

/-- Signed Pfaffian of the actual scaled skew numerator at the good
prime, not the determinant of the underlying unsigned carrier. -/
theorem scaledPfaffian_mod13 :
    pf6 ((130001 : ZMod 13) • baseSkew (7 : ZMod 13) + perturbation) = 12 := by
  decide

theorem scaledPfaffian_mod13_ne_zero :
    pf6 ((130001 : ZMod 13) • baseSkew (7 : ZMod 13) + perturbation) ≠ 0 := by
  rw [scaledPfaffian_mod13]
  decide


/-- Division-free Cayley numerator: the first positive relative two-plane
has metric diag(theta,theta*pi), pi=2-theta. This preserves the signed
determinant, even when the normalized entries have large denominators. -/
theorem cayley_plane_numerator (n pi : ℚ) :
    (n^2-pi)^2+pi*(2*n)^2=(n^2+pi)^2 := by ring

theorem cayley_plane_det (n pi : ℚ) (h : n^2+pi ≠ 0) :
    ((n^2-pi)/(n^2+pi))^2 -
      ((-2*n*pi)/(n^2+pi))*((2*n)/(n^2+pi))=1 := by
  field_simp [h] <;> ring

/-- The actual seed off-block entry after the first-plane rotation.
The common factor D*theta is a unit at the selected prime over 29. -/
theorem cayley_seed_entry (n theta D : ℚ)
    (ht : theta ≠ 0) (hp : 2-theta ≠ 0) (hD : D ≠ 0)
    (hn : n^2+(2-theta) ≠ 0) :
    ((n^2-(2-theta))/(n^2+(2-theta)))*(-4/(D*theta)) +
      ((-2*n*(2-theta))/(n^2+(2-theta)))*(-5/(D*theta*(2-theta))) =
      (-4*(n^2-(2-theta))+10*n)/(D*theta*(n^2+(2-theta))) := by
  field_simp [ht,hp,hD,hn] <;> ring

/-- Explicit noncancelling residue. No claim that rational correspondences
have uniformly bounded degree follows from this arithmetic identity. -/
theorem cayley_seed_residue29 :
    (-4*((1 : ZMod 29)^2-(2-3))+10*1) = 2 := by decide


/-- One complementary triple pair of the actual nonsplit middle star.
The two signed weights multiply to -pi; no square root is chosen. -/
def middleStarBlock {F : Type*} [Field F] (a b : F) :
    Matrix (Fin 2) (Fin 2) F := !![0,-b;a,0]

theorem middleStarBlock_square {F : Type*} [Field F] (a b pi : F)
    (h : a*b=pi) :
    middleStarBlock a b * middleStarBlock a b =
      (-pi) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [middleStarBlock, Matrix.mul_apply, Fin.sum_univ_succ, mul_comm, h]

/-- The actual cubic discriminant field has generator j with j²=theta-2.
This substitution is the degree-six relation, not a split surrogate. -/
theorem middleStar_field_polynomial {F : Type*} [Field F] (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    j^6+7*j^4+14*j^2+7=0 := by
  calc
    j^6+7*j^4+14*j^2+7 =
      (j^2+2)^3+(j^2+2)^2-2*(j^2+2)-1 := by ring
    _ = 0 := by rw [hj]; convert ht using 1 <;> ring


/-- The original nonsplit star field is the seventh cyclotomic field.
This is a signed algebraic scalar identity on the commuting F[J] action;
it does not manufacture an algebraic correspondence on the generic K3. -/
def middleCyclotomicLift {F : Type*} [Field F] (theta j : F) : F :=
  (theta+(1-theta-theta^2)*j)/2

theorem middleCyclotomicLift_quad {F : Type*} [Field F] [CharZero F]
    (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    (middleCyclotomicLift theta j)^2-
      theta*middleCyclotomicLift theta j+1=0 := by
  unfold middleCyclotomicLift
  linear_combination ((theta^2+theta-1)^2/4)*(sub_eq_zero.mpr hj) +
    ((theta-2)*(theta+1)/4)*ht

theorem middleCyclotomicLift_recovers_star {F : Type*} [Field F] [CharZero F]
    (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    (middleCyclotomicLift theta j)^4-(middleCyclotomicLift theta j)^3=j := by
  let r := middleCyclotomicLift theta j
  have hq : r^2-theta*r+1=0 := middleCyclotomicLift_quad theta j ht hj
  have hrem : 2*r+theta^2*(-2*r-1)+theta+1-j=0 := by
    dsimp [r,middleCyclotomicLift]
    linear_combination (j*theta-1)*ht
  change r^4-r^3=j
  linear_combination (r^2+r*(theta-1)+theta^2-theta-1)*hq+r*ht+hrem

theorem middleCyclotomicLift_phi7 {F : Type*} [Field F] [CharZero F]
    (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    let r := middleCyclotomicLift theta j
    r^6+r^5+r^4+r^3+r^2+r+1=0 := by
  dsimp only
  let r := middleCyclotomicLift theta j
  have hq : r^2-theta*r+1=0 := middleCyclotomicLift_quad theta j ht hj
  change r^6+r^5+r^4+r^3+r^2+r+1=0
  linear_combination
    (r^4+r^3*(theta+1)+r^2*(theta^2+theta)+
      r*(theta^3+theta^2-theta)+theta^4+theta^3-2*theta^2-theta+1)*hq+
    (r*theta^2-r-theta)*ht


/-- The ORIGINAL signed cyclotomic lift has seventh power one, not
merely a matching trace or unsigned dimension count. This is field
arithmetic, not an algebraic-correspondence existence assertion. -/
theorem middleCyclotomicLift_seventh {F : Type*} [Field F] [CharZero F]
    (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    (middleCyclotomicLift theta j)^7=1 := by
  have hphi := middleCyclotomicLift_phi7 theta j ht hj
  dsimp only at hphi
  linear_combination (middleCyclotomicLift theta j-1)*hphi

/-- The order-seven action is nonidentity in characteristic zero. -/
theorem middleCyclotomicLift_nontrivial {F : Type*} [Field F] [CharZero F]
    (theta j : F)
    (ht : theta^3+theta^2-2*theta-1=0)
    (hj : j^2=theta-2) :
    middleCyclotomicLift theta j ≠ 1 := by
  intro he
  have hphi := middleCyclotomicLift_phi7 theta j ht hj
  dsimp only at hphi
  rw [he] at hphi
  norm_num at hphi


/-- Reuse the ORIGINAL trace Gram rather than constructing another
orientation-coordinate chart. Its entries are actual traces of powers
of the multiplication matrix on (1,theta,theta²). -/
theorem traceGram_eq_companion_trace (i j : Fin 3) :
    traceGram i j = Matrix.trace (thetaMultiplication ^ (i.val+j.val)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- The coefficient pi=2-theta is invertible in the actual cubic
field: its inverse numerator is theta²+3theta+4, denominator seven. -/
theorem middlePi_inverse_numerator {F : Type*} [Field F] (theta : F)
    (ht : theta^3+theta^2-2*theta-1=0) :
    (2-theta)*(theta^2+3*theta+4)=7 := by
  linear_combination -ht

def middlePiMultiplication : Matrix (Fin 3) (Fin 3) ℚ :=
  2 • (1 : Matrix (Fin 3) (Fin 3) ℚ) - thetaMultiplication

def middlePiInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  (1/7 : ℚ) • (thetaMultiplication^2 + 3 • thetaMultiplication +
    4 • (1 : Matrix (Fin 3) (Fin 3) ℚ))

theorem middlePiMultiplication_inverse :
    middlePiMultiplication * middlePiInverse = 1 ∧
    middlePiInverse * middlePiMultiplication = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- In the actual rank-20 F-linear middle-star block, the three
rational traces of theta^j J A recover the coordinate vector of b
from tr_F(JA)=-20*pi*b. This proves the arithmetic inverse, not the
existence of a nonscalar algebraic correspondence or the motive weld. -/
def middleOrientationTraceEncoder : Matrix (Fin 3) (Fin 3) ℚ :=
  (-20 : ℚ) • (traceGram * middlePiMultiplication)

def middleOrientationTraceDecoder : Matrix (Fin 3) (Fin 3) ℚ :=
  (-1/20 : ℚ) • (middlePiInverse * traceDual)

theorem middleOrientationTrace_roundTrip :
    middleOrientationTraceEncoder * middleOrientationTraceDecoder = 1 ∧
    middleOrientationTraceDecoder * middleOrientationTraceEncoder = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

#print axioms traceGram_eq_companion_trace
#print axioms middleOrientationTrace_roundTrip


/-- The original projected scalar algebra cannot generate its missing
orientation by commuting inside the projected carrier.  Ambient
correspondences may nevertheless carry a nonzero excursion through
the complementary projector.  Keep that actual face residual. -/
theorem projected_commutator_excursion {R : Type*} [Ring R]
    (P A B : R) (hP : P*P=P) :
    P*(A*B-B*A)*P -
      ((P*A*P)*(P*B*P)-(P*B*P)*(P*A*P)) =
      P*A*(1-P)*B*P-P*B*(1-P)*A*P := by
  calc
    _ = P*(A*B-B*A)*P -
      (P*A*(P*P)*B*P-P*B*(P*P)*A*P) := by noncomm_ring
    _ = _ := by rw [hP]; noncomm_ring

theorem projected_commuting_corner_excursion {R : Type*} [Ring R]
    (P A B : R) (hP : P*P=P)
    (hc : (P*A*P)*(P*B*P)=(P*B*P)*(P*A*P)) :
    P*(A*B-B*A)*P = P*A*(1-P)*B*P-P*B*(1-P)*A*P := by
  have h := projected_commutator_excursion P A B hP
  rw [hc, sub_self, sub_zero] at h
  exact h

/-- Inside the nonsplit field itself an involutive action is only
plus or minus the identity.  No orientation generator follows from
merely adjoining more involutions in that commutative field. -/
theorem field_involution_scalar {F : Type*} [Field F] (x : F)
    (hx : x*x=1) : x=1 ∨ x= -1 := by
  have h : (x-1)*(x+1)=0 := by
    calc
      (x-1)*(x+1) = x*x-1 := by ring
      _ = 0 := by rw [hx, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

#print axioms projected_commutator_excursion
#print axioms field_involution_scalar


/-- The scalar trace of A=a+bJ on the actual F-rank-20 block is
20a. Together with the existing orientation encoder this gives a
complete six-rational-coordinate decoder, not only a b-probe. -/
def middleScalarTraceEncoder : Matrix (Fin 3) (Fin 3) ℚ :=
  (20 : ℚ) • traceGram

def middleScalarTraceDecoder : Matrix (Fin 3) (Fin 3) ℚ :=
  (1/20 : ℚ) • traceDual

theorem middleScalarTrace_roundTrip :
    middleScalarTraceEncoder * middleScalarTraceDecoder = 1 ∧
    middleScalarTraceDecoder * middleScalarTraceEncoder = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- If the actual recovered coefficient b has its cubic characteristic
relation with nonzero constant, its inverse is a quadratic polynomial.
This gives an explicit rational-polynomial inverse in the already
realized scalar field, not a choice of an additional cycle. -/
theorem cubic_coefficient_inverse {F : Type*} [Field F]
    (b c2 c1 c0 : F)
    (h : b^3+c2*b^2+c1*b+c0=0) (hc : c0 ≠ 0) :
    b*(-(b^2+c2*b+c1)/c0)=1 := by
  field_simp [hc]
  linear_combination -h

#print axioms middleScalarTrace_roundTrip
#print axioms cubic_coefficient_inverse


/-- Cyclic trace identifies the orientation-sensitive commutator
query. A candidate ambient action commuting with the supported
orientation cannot pay this query, regardless of its size. -/
theorem orientation_trace_cyclic_obstruction {R S : Type*}
    [Ring R] [AddCommGroup S] (tr : R →+ S)
    (cyclic : ∀ x y : R, tr (x*y)=tr (y*x))
    (j a b : R) (h : j*a=a*j) :
    tr (j*(a*b-b*a))=0 := by
  rw [mul_sub, map_sub]
  have hh : tr (j*(a*b))=tr (j*(b*a)) := by
    calc
      tr (j*(a*b))=tr ((j*a)*b) := by rw [mul_assoc]
      _=tr ((a*j)*b) := by rw [h]
      _=tr (a*(j*b)) := by rw [mul_assoc]
      _=tr ((j*b)*a) := cyclic _ _
      _=tr (j*(b*a)) := by rw [mul_assoc]
  rw [hh, sub_self]

#print axioms orientation_trace_cyclic_obstruction


/-- Actual complementary correspondence transfer: a left inverse
on the selected object transports a genuine intertwiner from the
ambient image. Neither the inverse nor the target cycle is assumed
algebraic by this ring identity. -/
theorem complementary_intertwiner_transfer {R : Type*} [Ring R]
    (P J S T A : R) (hP : P*J=J) (hTS : T*S=P)
    (hAS : A*S=S*J) :
    T*A*S=J := by
  calc
    T*A*S = T*(A*S) := by rw [mul_assoc]
    _ = T*(S*J) := by rw [hAS]
    _ = (T*S)*J := by rw [mul_assoc]
    _ = J := by rw [hTS,hP]

#print axioms complementary_intertwiner_transfer


/-- In the actual totally real scalar field the square of the
skew part is a nonpositive scalar. No oriented sign is needed to
test nonscalar action; reconstruction still requires orientation. -/
theorem middle_orientation_square {F : Type*} [Field F] [CharZero F]
    (a b j p : F) (hj : j*j = -p) :
    ((a+b*j)-(a-b*j))^2 = -4*p*b^2 := by
  calc
    _ = 4*b^2*(j*j) := by ring
    _ = _ := by rw [hj]; ring

theorem middle_orientation_energy_zero_iff (p b : ℝ) (hp : 0<p) :
    4*p*b^2=0 ↔ b=0 := by
  constructor
  · intro h
    have hb : b^2=0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt (by positivity : 0 < 4*p))
    exact (mul_eq_zero.mp (by simpa [pow_two] using hb : b*b=0)).elim id id
  · intro h
    simp [h]

#print axioms middle_orientation_square
#print axioms middle_orientation_energy_zero_iff


/-- Trace of (2-theta)b^2 on the actual cubic basis. This exact
triangular factorization gives the minimal scalar zero-test for the
orientation coefficient; it is not a reconstruction of its sign. -/
def middleOrientationEnergy (x y z : ℚ) : ℚ :=
  7*x^2+14*y^2+42*z^2-14*x*y+28*x*z-42*y*z

theorem middleOrientationEnergy_squares (x y z : ℚ) :
    middleOrientationEnergy x y z =
      7*((x-y+2*z)^2+(y-z)^2+z^2) := by
  unfold middleOrientationEnergy
  ring

theorem middleOrientationEnergy_zero_iff (x y z : ℚ) :
    middleOrientationEnergy x y z = 0 ↔ x=0 ∧ y=0 ∧ z=0 := by
  rw [middleOrientationEnergy_squares]
  constructor
  · intro h
    have hz : z=0 := by nlinarith [sq_nonneg (x-y+2*z),sq_nonneg (y-z),sq_nonneg z]
    rw [hz] at h
    have hy : y=0 := by nlinarith [sq_nonneg (x-y)]
    rw [hy] at h
    have hx : x=0 := by nlinarith
    exact ⟨hx,hy,hz⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

#print axioms middleOrientationEnergy_squares
#print axioms middleOrientationEnergy_zero_iff


/-- The literal contraction of an alternating pair with a symmetric
metric cancels against the swapped tensor entry. This is the local
Brauer contraction leaf on the original middle exterior carrier. -/
theorem alternating_symmetric_contraction_pair {F : Type*} [Field F]
    (g h a b : F) (hg : h=g) (ha : b = -a) :
    g*a+h*b=0 := by rw [hg,ha]; ring

theorem alternating_diagonal_zero {F : Type*} [Field F] [CharZero F]
    (a : F) (h : a = -a) : a=0 := by
  linear_combination (1/2 : F) * h

#print axioms alternating_symmetric_contraction_pair
#print axioms alternating_diagonal_zero


/-- The actual complementary-pair skew form is reconstructed by
raising its second slot through an invertible symmetric metric.
This is the local tensor transfer, not an algebraicity assertion. -/
theorem oriented_pair_raising {F : Type*} [Field F]
    (g h a b : F) (hg : g≠0) (hh : h≠0)
    (hab : g*b=h*a) :
    (g*b)/h=a ∧ (h*a)/g=b := by
  constructor
  · apply (div_eq_iff hh).2
    rw [hab]; ring
  · apply (div_eq_iff hg).2
    rw [←hab]; ring

#print axioms oriented_pair_raising


/-- For complementary middle triples g,h are products of the original
diagonal metric entries. Their product is det(q)=t²*pi with
t=theta*pi. Lowering the normalized star's second slot recovers
the alternating determinant coefficient, with its signed partner. -/
theorem middle_determinant_normalization {F : Type*} [Field F]
    (g h t pi : F) (ht : t≠0) (hd : g*h=t^2*pi) :
    h*(g/t)=t*pi ∧ g*(-h/t)=-(t*pi) := by
  have hpos : h*(g/t)=t*pi := by
    calc
      h*(g/t) = (g*h)/t := by ring
      _ = t*pi := by rw [hd]; field_simp [ht] <;> ring
  constructor
  · exact hpos
  · calc
      g*(-h/t) = -(h*(g/t)) := by ring
      _ = -(t*pi) := by rw [hpos]

#print axioms middle_determinant_normalization


/-- The determinant-pairing square is a metric Gram determinant.
This determines the unoriented tensor square, not a signed
algebraic volume generator. -/
theorem relative_volume_pair_product {F : Type*} [Field F]
    (A D B : Matrix (Fin 6) (Fin 6) F) :
    (A.transpose * D * B).det = A.det * D.det * B.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

#print axioms relative_volume_pair_product


/-- Odd relative norm and two relative pair observations recover all
three orientation signs. This is coefficient recovery, not algebraicity
of the norm or pair tensors. -/
theorem cubic_orientation_anchor {F : Type*} [Field F]
    (a b c : F) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) :
    (a*b*c)*(b*c)=a ∧
    (a*b*c)*(a*c)=b ∧
    (a*b*c)*(a*b)=c := by
  constructor
  · calc
      (a*b*c)*(b*c) = a*b^2*c^2 := by ring
      _ = a := by rw [hb,hc]; ring
  · constructor
    · calc
        (a*b*c)*(a*c) = b*a^2*c^2 := by ring
        _ = b := by rw [ha,hc]; ring
    · calc
        (a*b*c)*(a*b) = c*a^2*b^2 := by ring
        _ = c := by rw [ha,hb]; ring

#print axioms cubic_orientation_anchor


/-- Repeated contraction of an odd tensor power of an orientation
line removes pairs only. This scalar identity is not an assertion
that any odd tensor is algebraic. -/
theorem odd_orientation_contraction {F : Type*} [Field F]
    (x q : F) (hq : q ≠ 0) (h : x^2=q) (n : ℕ) :
    x^(2*n+1)/q^n=x := by
  apply (div_eq_iff (pow_ne_zero _ hq)).2
  rw [pow_succ, pow_mul, h]
  ring

#print axioms odd_orientation_contraction

end DASHI.Hodge.CubicCM
