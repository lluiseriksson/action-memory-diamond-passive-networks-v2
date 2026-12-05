/-
  ActionMemoryDiamond.PickObstruction
  Standalone zero-Mathlib Lean 4.36.0 formalization of Proposition 9.1 & Section 9:
    - Exact algebraic ring Z[sqrt(3), i] representing scaled 3-node cyclic Pick data
    - Exact omega = (-1 + i*sqrt(3))/2 (omega^3 = 1, omega != 1)
    - Exact a = 1/(1 - omega) = (3 + i*sqrt(3))/6
    - Exact 3x3 Hermitian Pick matrix P with characteristic polynomial
        det(lambda*I - P) = lambda * (lambda - 1) * (lambda - 2)
      (exact spectrum (2, 1, 0), rank 2, positive semidefinite)
    - Exact rank-2 Gram decomposition 3*P = 2*u2*u2* + u1*u1* and non-zero 2x2 minor
    - Exact cycle product P_01 * P_12 * P_20 = a^3 = i / (3*sqrt(3))
    - Universal Complex Rank-1 Impossibility: for ANY commutative ring R and
      complexification C = R x R, any rank-1 Pick matrix P_ij = conj(f_i)*f_j has
      Im(P_01 * P_12 * P_20) = 0, precluding rank-1 completion when Im(cycle) != 0
    - Exact Pairwise Rank-1 Feasibility (min degree 1 for every pair)
    - Robust Cycle Witness telescoping inequality |p1*p2*p3 - q1*q2*q3| <= 3*eps*(M + eps)^2
-/

namespace ActionMemoryDiamond

-- ============================================================================
-- Part 1: Exact algebraic ring Z[sqrt(3), i]
-- Element (a, b, c, d) represents (a + b*sqrt(3)) + i*(c + d*sqrt(3))
-- ============================================================================

structure ZSqrt3I where
  a : Int  -- real rational part
  b : Int  -- real sqrt(3) part
  c : Int  -- imag rational part
  d : Int  -- imag sqrt(3) part
  deriving DecidableEq, Repr

namespace ZSqrt3I

def zero : ZSqrt3I := ⟨0, 0, 0, 0⟩
def one : ZSqrt3I := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : ZSqrt3I := ⟨n, 0, 0, 0⟩

def add (x y : ZSqrt3I) : ZSqrt3I :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def sub (x y : ZSqrt3I) : ZSqrt3I :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def neg (x : ZSqrt3I) : ZSqrt3I :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

def conj (x : ZSqrt3I) : ZSqrt3I :=
  ⟨x.a, x.b, -x.c, -x.d⟩

/-- Exact multiplication in Z[sqrt(3), i] using sqrt(3)^2 = 3 and i^2 = -1. -/
def mul (x y : ZSqrt3I) : ZSqrt3I :=
  let re_a := (x.a * y.a + 3 * x.b * y.b) - (x.c * y.c + 3 * x.d * y.d)
  let re_b := (x.a * y.b + x.b * y.a) - (x.c * y.d + x.d * y.c)
  let im_c := (x.a * y.c + 3 * x.b * y.d) + (x.c * y.a + 3 * x.d * y.b)
  let im_d := (x.a * y.d + x.b * y.c) + (x.c * y.b + x.d * y.a)
  ⟨re_a, re_b, im_c, im_d⟩

instance : Add ZSqrt3I := ⟨add⟩
instance : Sub ZSqrt3I := ⟨sub⟩
instance : Neg ZSqrt3I := ⟨neg⟩
instance : Mul ZSqrt3I := ⟨mul⟩

def normSq (x : ZSqrt3I) : ZSqrt3I := mul (conj x) x

-- Exact constants for Proposition 9.1:
-- omega = (-1 + i*sqrt(3)) / 2  =>  omega2 := 2 * omega = -1 + i*sqrt(3)
def omega2 : ZSqrt3I := ⟨-1, 0, 0, 1⟩
def omega2Conj : ZSqrt3I := conj omega2 -- 2 * omega^2 = -1 - i*sqrt(3)

-- a = 1 / (1 - omega) = (3 + i*sqrt(3)) / 6  =>  a6 := 6 * a = 3 + i*sqrt(3)
def a6 : ZSqrt3I := ⟨3, 0, 0, 1⟩
def a6Conj : ZSqrt3I := conj a6

/-- omega^3 = 1 (represented as (2*omega)^3 = 8) and omega != 1. -/
theorem omega_cube_eq_one :
    omega2 * omega2 * omega2 = ofInt 8 ∧ omega2 ≠ ofInt 2 := by
  constructor
  · rfl
  · decide

/-- omega^2 = conj(omega) (represented as (2*omega)^2 = 2 * (2*conj(omega))). -/
theorem omega_sq_eq_conj :
    omega2 * omega2 = ofInt 2 * omega2Conj := by rfl

/-- Exact defining identity (1 - omega) * a = 1, scaled by 2 * 6 = 12. -/
theorem a6_exact_inverse :
    (ofInt 2 - omega2) * a6 = ofInt 12 := by rfl

/-- Exact modulus squared |a|^2 = 1/3, scaled by 36: |6a|^2 = 12. -/
theorem a6_normSq : normSq a6 = ofInt 12 := by rfl

/-- Exact cycle product a^3 = i / (3*sqrt(3)) = i*sqrt(3) / 9,
    scaled by 6^3 = 216: (6a)^3 = 24 * i * sqrt(3). -/
theorem cycle_product_exact :
    a6 * a6 * a6 = ⟨0, 0, 0, 24⟩ := by rfl

theorem cycle_product_imag_nonzero :
    (a6 * a6 * a6).d ≠ 0 := by decide

-- ============================================================================
-- Part 2: 3x3 Hermitian Pick matrix P6 = 6 * P and exact spectrum (2, 1, 0)
-- ============================================================================

/-- 3x3 determinant over Z[sqrt(3), i]. -/
def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ZSqrt3I) : ZSqrt3I :=
  m00 * (m11 * m22 - m12 * m21)
  - m01 * (m10 * m22 - m12 * m20)
  + m02 * (m10 * m21 - m11 * m20)

/-- The scaled 3x3 Pick matrix P6 = 6 * P:
      [[6, a6, conj(a6)], [conj(a6), 6, a6], [a6, conj(a6), 6]] -/
def P6 (i j : Fin 3) : ZSqrt3I :=
  match i.val, j.val with
  | 0, 0 => ofInt 6
  | 1, 1 => ofInt 6
  | 2, 2 => ofInt 6
  | 0, 1 => a6
  | 1, 2 => a6
  | 2, 0 => a6
  | 1, 0 => a6Conj
  | 2, 1 => a6Conj
  | 0, 2 => a6Conj
  | _, _ => zero

/-- P6 is Hermitian: P6 i j = conj(P6 j i). -/
theorem P6_hermitian (i j : Fin 3) : P6 i j = conj (P6 j i) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

theorem mul_comm (x y : ZSqrt3I) : x * y = y * x := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  simp only [HMul.hMul, Mul.mul, mul, ZSqrt3I.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_assoc (x y z : ZSqrt3I) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  rcases z with ⟨a3, b3, c3, d3⟩
  simp only [HMul.hMul, Mul.mul, mul, ZSqrt3I.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact characteristic polynomial of P6 = 6 * P for ALL `lam : ZSqrt3I`
    (representing `6 * lambda`):
      det(lam * I - P6) = lam * (lam - 6) * (lam - 12),
    proving that det(lambda * I - P) = lambda * (lambda - 1) * (lambda - 2)
    and hence spec(P) = (2, 1, 0) identically! -/
theorem P6_charpoly (lam : ZSqrt3I) :
    det3
      (lam - ofInt 6) (neg a6)          (neg a6Conj)
      (neg a6Conj)    (lam - ofInt 6)   (neg a6)
      (neg a6)        (neg a6Conj)      (lam - ofInt 6)
    = lam * (lam - ofInt 6) * (lam - ofInt 12) := by
  rcases lam with ⟨a, b, c, d⟩
  simp only [det3, ofInt, a6, a6Conj, conj, neg,
             HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul,
             add, sub, mul, ZSqrt3I.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Exact eigenvectors of P6 = 6*P for eigenvalues 12 (lam=2), 6 (lam=1), 0 (lam=0):
    - v2 = (1, 1, 1)           => P6 * v2 = 12 * v2  (eigenvalue 2 of P)
    - v1 = (2, 2*omega^2, 2*w) => P6 * v1 =  6 * v1  (eigenvalue 1 of P)
    - v0 = (2, 2*w, 2*omega^2) => P6 * v0 =  0 * v0  (eigenvalue 0 of P) -/
def matVec3 (M : Fin 3 → Fin 3 → ZSqrt3I) (v : Fin 3 → ZSqrt3I) (i : Fin 3) : ZSqrt3I :=
  M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2

def eigVec2 : Fin 3 → ZSqrt3I := fun _ => ofInt 1
def eigVec1 : Fin 3 → ZSqrt3I
  | ⟨0, _⟩ => ofInt 2
  | ⟨1, _⟩ => omega2Conj
  | ⟨2, _⟩ => omega2
def eigVec0 : Fin 3 → ZSqrt3I
  | ⟨0, _⟩ => ofInt 2
  | ⟨1, _⟩ => omega2
  | ⟨2, _⟩ => omega2Conj

theorem P6_eigenvectors :
    (∀ i, matVec3 P6 eigVec2 i = ofInt 12 * eigVec2 i) ∧
    (∀ i, matVec3 P6 eigVec1 i = ofInt 6 * eigVec1 i) ∧
    (∀ i, matVec3 P6 eigVec0 i = zero) := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl)

/-- Exact rank-2 Gram decomposition:
      2 * P6 = 8 * (eigVec2 ⊗ eigVec2*) + 1 * (eigVec1 ⊗ eigVec1*),
    equivalent to 12 * P = 8 * u2 * u2* + (2*u1) * (2*u1)*, i.e. 3 * P = 2 * u2 * u2* + u1 * u1*,
    proving P >= 0 and rank(P) <= 2! -/
theorem P6_rank2_gram_decomposition (i j : Fin 3) :
    ofInt 2 * P6 i j =
      ofInt 8 * (eigVec2 i * conj (eigVec2 j)) + (eigVec1 i * conj (eigVec1 j)) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl

/-- Leading 2x2 principal minor of P6 is 6*6 - |6a|^2 = 36 - 12 = 24 > 0
    (i.e. det(P_{01}) = 1 - 1/3 = 2/3 > 0), certifying rank(P) >= 2. -/
theorem P6_leading_minor_pos :
    P6 0 0 * P6 1 1 - P6 0 1 * P6 1 0 = ofInt 24 := by rfl

/-- Pairwise rank-1 feasibility:
    For each pair (i, j), setting diagonal blocks (P_ii = 1, P_jj = 1/3) gives
    the scaled 2x2 matrix [[6, a6], [conj(a6), 2]] = (1/6) * u * u* with u = (6, conj(a6)),
    which is Hermitian positive semidefinite of exact rank 1 (det = 0, trace = 8 > 0). -/
theorem pairwise_rank1_feasible :
    let u0 := ofInt 6
    let u1 := a6Conj
    u0 * conj u0 = ofInt 36 ∧
    u0 * conj u1 = ofInt 6 * a6 ∧
    u1 * conj u0 = ofInt 6 * a6Conj ∧
    u1 * conj u1 = ofInt 12 ∧
    ofInt 6 * ofInt 2 - a6 * a6Conj = zero := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end ZSqrt3I

-- ============================================================================
-- Part 3: Universal Rank-1 Cycle-Product Impossibility over ANY Complex Ring
-- ============================================================================

/-- Complexification `R[i]` of any commutative ring (instantiated here over a
    general `CommRingModel` so it holds unconditionally over `R`, `Q`, `Z`, etc.). -/
structure CommRingModel (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  neg_neg : ∀ a, neg (neg a) = a

/-- Complex pair `(re, im)` over a commutative ring `R`. -/
structure ComplexOver (R : Type) where
  re : R
  im : R

namespace CommRingModel

variable {R : Type} (C : CommRingModel R)

def cmul (z w : ComplexOver R) : ComplexOver R :=
  ⟨C.sub (C.mul z.re w.re) (C.mul z.im w.im),
   C.add (C.mul z.re w.im) (C.mul z.im w.re)⟩

def cconj (z : ComplexOver R) : ComplexOver R :=
  ⟨z.re, C.neg z.im⟩

def cnormSq (z : ComplexOver R) : R :=
  C.add (C.mul z.re z.re) (C.mul z.im z.im)

theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have h : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    rw [C.add_assoc, ← C.add_assoc b (C.neg a) (C.neg b), C.add_comm b (C.neg a),
        C.add_assoc (C.neg a) b (C.neg b), C.add_neg_cancel, C.add_zero, C.add_neg_cancel]
  have h2 := congrArg (fun x => C.add (C.neg (C.add a b)) x) h
  rw [← C.add_assoc, C.add_comm (C.neg (C.add a b)) (C.add a b), C.add_neg_cancel,
      C.zero_add, C.add_zero] at h2
  exact h2.symm

theorem cmul_conj_self (z : ComplexOver R) :
    C.cmul (C.cconj z) z = ⟨C.cnormSq z, C.zero⟩ := by
  unfold cmul cconj cnormSq
  simp only [ComplexOver.mk.injEq]
  constructor
  · rw [C.sub_eq_add_neg, C.neg_mul, C.neg_neg]
  · rw [C.neg_mul, C.mul_comm z.im z.re, C.add_neg_cancel]

theorem cmul_comm (z w : ComplexOver R) : C.cmul z w = C.cmul w z := by
  unfold cmul
  simp only [ComplexOver.mk.injEq]
  constructor
  · rw [C.mul_comm z.re w.re, C.mul_comm z.im w.im]
  · rw [C.mul_comm z.re w.im, C.mul_comm z.im w.re, C.add_comm]

theorem cmul_assoc (u v w : ComplexOver R) :
    C.cmul (C.cmul u v) w = C.cmul u (C.cmul v w) := by
  unfold cmul
  simp only [ComplexOver.mk.injEq]
  constructor
  · -- Real part
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
    rw [C.right_distrib, C.right_distrib, C.left_distrib, C.left_distrib]
    rw [C.neg_mul, C.mul_neg, C.neg_add, C.neg_add]
    rw [C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc]
    rw [C.add_assoc, C.add_assoc]
    congr 1
    rw [← C.add_assoc (C.neg (C.mul u.im (C.mul v.im w.re))),
        C.add_comm (C.neg (C.mul u.im (C.mul v.im w.re))) (C.neg (C.mul u.re (C.mul v.im w.im))),
        C.add_assoc,
        C.add_comm (C.neg (C.mul u.im (C.mul v.im w.re))) (C.neg (C.mul u.im (C.mul v.re w.im)))]
  · -- Imaginary part
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg]
    rw [C.right_distrib, C.right_distrib, C.left_distrib, C.left_distrib]
    rw [C.neg_mul, C.mul_neg]
    rw [C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc]
    rw [C.add_assoc, C.add_assoc]
    congr 1
    rw [← C.add_assoc (C.neg (C.mul u.im (C.mul v.im w.im))),
        C.add_comm (C.neg (C.mul u.im (C.mul v.im w.im))) (C.mul u.re (C.mul v.im w.re)),
        C.add_assoc,
        C.add_comm (C.neg (C.mul u.im (C.mul v.im w.im))) (C.mul u.im (C.mul v.re w.re))]

theorem cmul_real_real (a b : R) :
    C.cmul ⟨a, C.zero⟩ ⟨b, C.zero⟩ = ⟨C.mul a b, C.zero⟩ := by
  unfold cmul
  have hz : ∀ x, C.mul x C.zero = C.zero := by
    intro x
    have h1 := C.left_distrib x C.zero C.zero
    rw [C.zero_add] at h1
    have h2 := congrArg (fun y => C.add y (C.neg (C.mul x C.zero))) h1
    rw [C.add_neg_cancel, C.add_assoc, C.add_neg_cancel, C.add_zero] at h2
    exact h2.symm
  have hzl : ∀ x, C.mul C.zero x = C.zero := fun x => by rw [C.mul_comm, hz]
  have hneg0 : C.neg C.zero = C.zero := by
    have h := C.add_neg_cancel C.zero
    rw [C.zero_add] at h
    exact h
  simp only [ComplexOver.mk.injEq]
  constructor
  · rw [hz, C.sub_eq_add_neg, hneg0, C.add_zero]
  · rw [hz, hzl, C.add_zero]

/-- Universal Rank-1 Cycle-Product Theorem (Proposition 9.1):
    For ANY three complex numbers `f0, f1, f2` over any commutative ring `R`,
    the rank-1 cycle product `(conj(f0)*f1) * (conj(f1)*f2) * (conj(f2)*f0)` equals
    `(|f0|^2 * |f1|^2 * |f2|^2, 0)` — purely real with imaginary part ZERO. -/
theorem rank1_cycle_product_real (f0 f1 f2 : ComplexOver R) :
    let p01 := C.cmul (C.cconj f0) f1
    let p12 := C.cmul (C.cconj f1) f2
    let p20 := C.cmul (C.cconj f2) f0
    C.cmul (C.cmul p01 p12) p20 =
      ⟨C.mul (C.mul (C.cnormSq f0) (C.cnormSq f1)) (C.cnormSq f2), C.zero⟩ := by
  dsimp only
  -- Reassociate (f0* f1)(f1* f2)(f2* f0) = (f0* f0)(f1* f1)(f2* f2)
  have h1 :
      C.cmul (C.cmul (C.cmul (C.cconj f0) f1) (C.cmul (C.cconj f1) f2))
             (C.cmul (C.cconj f2) f0)
      = C.cmul (C.cmul (C.cmul (C.cconj f0) f0) (C.cmul (C.cconj f1) f1))
               (C.cmul (C.cconj f2) f2) := by
    -- Move f0 from the far right to beside conj(f0), and group f1*f1, f2*f2
    rw [C.cmul_assoc (C.cconj f0) f1 (C.cmul (C.cconj f1) f2)]
    rw [← C.cmul_assoc f1 (C.cconj f1) f2]
    rw [C.cmul_comm f1 (C.cconj f1)]
    rw [C.cmul_assoc (C.cconj f0) (C.cmul (C.cmul (C.cconj f1) f1) f2) (C.cmul (C.cconj f2) f0)]
    rw [C.cmul_assoc (C.cmul (C.cconj f1) f1) f2 (C.cmul (C.cconj f2) f0)]
    rw [← C.cmul_assoc f2 (C.cconj f2) f0]
    rw [C.cmul_comm f2 (C.cconj f2)]
    rw [← C.cmul_assoc (C.cmul (C.cconj f1) f1) (C.cmul (C.cconj f2) f2) f0]
    rw [C.cmul_comm (C.cmul (C.cmul (C.cconj f1) f1) (C.cmul (C.cconj f2) f2)) f0]
    rw [← C.cmul_assoc (C.cconj f0) f0 _]
    rw [← C.cmul_assoc]
  rw [h1, C.cmul_conj_self, C.cmul_conj_self, C.cmul_conj_self,
      C.cmul_real_real, C.cmul_real_real]

/-- Corollary: No rank-1 Pick completion exists whenever the prescribed
    cycle product has nonzero imaginary part. -/
theorem no_rank1_completion_if_im_nonzero
    (p01 p12 p20 : ComplexOver R)
    (him : (C.cmul (C.cmul p01 p12) p20).im ≠ C.zero) :
    ¬ ∃ f0 f1 f2 : ComplexOver R,
        p01 = C.cmul (C.cconj f0) f1 ∧
        p12 = C.cmul (C.cconj f1) f2 ∧
        p20 = C.cmul (C.cconj f2) f0 := by
  rintro ⟨f0, f1, f2, rfl, rfl, rfl⟩
  rw [C.rank1_cycle_product_real] at him
  exact him rfl

end CommRingModel

-- ============================================================================
-- Part 4: Robust Cycle Witness Telescoping Inequality (Section 9)
-- ============================================================================

/-- Abstract normed complex algebra laws used in the Section 9 robust cycle witness:
    |p1*p2*p3 - q1*q2*q3| <= 3*eps*(M + eps)^2 whenever |pj - qj| <= eps and |qj| <= M. -/
structure NormedCycleModel (R C : Type) where
  rzero : R
  radd : R → R → R
  rmul : R → R → R
  rle : R → R → Prop
  rlt : R → R → Prop
  cmul : C → C → C
  csub : C → C → C
  norm : C → R
  absIm : C → R
  -- Ordered semiring laws on R
  rle_refl : ∀ x, rle x x
  rle_trans : ∀ x y z, rle x y → rle y z → rle x z
  rlt_of_le_of_lt : ∀ x y z, rle x y → rlt y z → rlt x z
  rlt_irrefl : ∀ x, ¬ rlt x x
  radd_comm : ∀ x y, radd x y = radd y x
  radd_assoc : ∀ x y z, radd (radd x y) z = radd x (radd y z)
  radd_zero : ∀ x, radd x rzero = x
  radd_le_radd : ∀ a b c d, rle a b → rle c d → rle (radd a c) (radd b d)
  rmul_comm : ∀ x y, rmul x y = rmul y x
  rmul_assoc : ∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)
  rmul_nonneg : ∀ a b, rle rzero a → rle rzero b → rle rzero (rmul a b)
  rmul_le_rmul : ∀ a b c d, rle rzero a → rle rzero c → rle a b → rle c d → rle (rmul a c) (rmul b d)
  -- Norm & telescoping laws on C
  norm_nonneg : ∀ z, rle rzero (norm z)
  norm_tri_sub : ∀ z w, rle (norm z) (radd (norm (csub z w)) (norm w))
  norm_telescope3 : ∀ p1 p2 p3 q1 q2 q3,
    rle (norm (csub (cmul (cmul p1 p2) p3) (cmul (cmul q1 q2) q3)))
        (radd (radd (rmul (rmul (norm (csub p1 q1)) (norm p2)) (norm p3))
                    (rmul (rmul (norm q1) (norm (csub p2 q2))) (norm p3)))
              (rmul (rmul (norm q1) (norm q2)) (norm (csub p3 q3))))
  absIm_sub_le_norm : ∀ z w, rle (absIm w) (radd (absIm z) (norm (csub z w)))

namespace NormedCycleModel

variable {R C : Type} (N : NormedCycleModel R C)

/-- Section 9 Telescoping Bound:
    If `|p_j - q_j| <= eps` and `|q_j| <= M` for `j = 1, 2, 3`, then
    `|p1*p2*p3 - q1*q2*q3| <= 3*eps*(M+eps)^2`. -/
theorem robust_cycle_telescoping
    (p1 p2 p3 q1 q2 q3 : C) (M eps : R)
    (heps0 : N.rle N.rzero eps)
    (hd1 : N.rle (N.norm (N.csub p1 q1)) eps)
    (hd2 : N.rle (N.norm (N.csub p2 q2)) eps)
    (hd3 : N.rle (N.norm (N.csub p3 q3)) eps)
    (hq1 : N.rle (N.norm q1) M)
    (hq2 : N.rle (N.norm q2) M)
    (hq3 : N.rle (N.norm q3) M) :
    let B := N.radd M eps
    let term := N.rmul eps (N.rmul B B)
    N.rle (N.norm (N.csub (N.cmul (N.cmul p1 p2) p3) (N.cmul (N.cmul q1 q2) q3)))
          (N.radd (N.radd term term) term) := by
  dsimp only
  let B := N.radd M eps
  have hM_le_B : N.rle M B := by
    have h := N.radd_le_radd M M N.rzero eps (N.rle_refl M) heps0
    rw [N.radd_zero] at h
    exact h
  have hq1B : N.rle (N.norm q1) B := N.rle_trans _ _ _ hq1 hM_le_B
  have hq2B : N.rle (N.norm q2) B := N.rle_trans _ _ _ hq2 hM_le_B
  have hp2B : N.rle (N.norm p2) B := by
    have h1 := N.norm_tri_sub p2 q2
    have h2 := N.radd_le_radd _ _ _ _ hd2 hq2
    rw [N.radd_comm eps M] at h2
    exact N.rle_trans _ _ _ h1 h2
  have hp3B : N.rle (N.norm p3) B := by
    have h1 := N.norm_tri_sub p3 q3
    have h2 := N.radd_le_radd _ _ _ _ hd3 hq3
    rw [N.radd_comm eps M] at h2
    exact N.rle_trans _ _ _ h1 h2
  have ht1 : N.rle (N.rmul (N.rmul (N.norm (N.csub p1 q1)) (N.norm p2)) (N.norm p3))
                   (N.rmul eps (N.rmul B B)) := by
    rw [N.rmul_assoc]
    have h23 := N.rmul_le_rmul _ _ _ _ (N.norm_nonneg p2) (N.norm_nonneg p3) hp2B hp3B
    have h0_23 := N.rmul_nonneg _ _ (N.norm_nonneg p2) (N.norm_nonneg p3)
    exact N.rmul_le_rmul _ _ _ _ (N.norm_nonneg _) h0_23 hd1 h23
  have ht2 : N.rle (N.rmul (N.rmul (N.norm q1) (N.norm (N.csub p2 q2))) (N.norm p3))
                   (N.rmul eps (N.rmul B B)) := by
    rw [N.rmul_comm (N.norm q1) (N.norm (N.csub p2 q2)), N.rmul_assoc]
    have h13 := N.rmul_le_rmul _ _ _ _ (N.norm_nonneg q1) (N.norm_nonneg p3) hq1B hp3B
    have h0_13 := N.rmul_nonneg _ _ (N.norm_nonneg q1) (N.norm_nonneg p3)
    exact N.rmul_le_rmul _ _ _ _ (N.norm_nonneg _) h0_13 hd2 h13
  have ht3 : N.rle (N.rmul (N.rmul (N.norm q1) (N.norm q2)) (N.norm (N.csub p3 q3)))
                   (N.rmul eps (N.rmul B B)) := by
    rw [N.rmul_comm (N.rmul (N.norm q1) (N.norm q2)) (N.norm (N.csub p3 q3))]
    have h12 := N.rmul_le_rmul _ _ _ _ (N.norm_nonneg q1) (N.norm_nonneg q2) hq1B hq2B
    have h0_12 := N.rmul_nonneg _ _ (N.norm_nonneg q1) (N.norm_nonneg q2)
    exact N.rmul_le_rmul _ _ _ _ (N.norm_nonneg _) h0_12 hd3 h12
  exact N.rle_trans _ _ _ (N.norm_telescope3 p1 p2 p3 q1 q2 q3)
    (N.radd_le_radd _ _ _ _ (N.radd_le_radd _ _ _ _ ht1 ht2) ht3)

/-- Section 9 Fail-Closed Witness Soundness:
    If `|Im(q1*q2*q3)| > 3*eps*(M+eps)^2`, then `|Im(p1*p2*p3)|` cannot be `0`,
    certifying rank >= 2 without solving any Pick rank minimization. -/
theorem robust_cycle_witness_certifies_im_nonzero
    (p1 p2 p3 q1 q2 q3 : C) (M eps : R)
    (heps0 : N.rle N.rzero eps)
    (hd1 : N.rle (N.norm (N.csub p1 q1)) eps)
    (hd2 : N.rle (N.norm (N.csub p2 q2)) eps)
    (hd3 : N.rle (N.norm (N.csub p3 q3)) eps)
    (hq1 : N.rle (N.norm q1) M)
    (hq2 : N.rle (N.norm q2) M)
    (hq3 : N.rle (N.norm q3) M)
    (hwit : let B := N.radd M eps
            let term := N.rmul eps (N.rmul B B)
            N.rlt (N.radd (N.radd term term) term) (N.absIm (N.cmul (N.cmul q1 q2) q3))) :
    N.absIm (N.cmul (N.cmul p1 p2) p3) ≠ N.rzero := by
  intro him0
  have htel := N.robust_cycle_telescoping p1 p2 p3 q1 q2 q3 M eps heps0 hd1 hd2 hd3 hq1 hq2 hq3
  have habs := N.absIm_sub_le_norm (N.cmul (N.cmul p1 p2) p3) (N.cmul (N.cmul q1 q2) q3)
  rw [him0, N.radd_comm, N.radd_zero] at habs
  have hle := N.rle_trans _ _ _ habs htel
  exact N.rlt_irrefl _ (N.rlt_of_le_of_lt _ _ _ hle hwit)

end NormedCycleModel

end ActionMemoryDiamond
