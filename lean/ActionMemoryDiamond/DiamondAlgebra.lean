/-
  ActionMemoryDiamond.DiamondAlgebra
  Standalone zero-Mathlib Lean 4.36.0 formalization of:
    - Theorem 3.1 / Corollary 3.2: Exact Action-Memory Diamond and d_min(A)
    - Discontinuous B = 0 boundary and topological jump at zero motion
    - Collapsed orthogonal diamond (forced A = pi * r when d = r)
    - Remark 6.1: Minkowski-sum greedy surplus allocator soundness
    - Corollary 8.1: Fail-closed noisy degree certificate & falsifier (with beta_lb >= 0)
-/

namespace ActionMemoryDiamond

/-- Abstract linearly ordered commutative additive group with positive period `T`
    and exact integer ceiling/floor maps relative to `T`.
    Models `R` with `T = 2*pi` as well as exact rational/integer instantiations.
    All laws are structure fields (zero global axioms). -/
structure OrderedPeriodModel (α : Type) where
  zero : α
  add : α → α → α
  sub : α → α → α
  neg : α → α
  le : α → α → Prop
  lt : α → α → Prop
  decLe : DecidableRel le
  decLt : DecidableRel lt
  nsmul : Nat → α → α
  period : α
  ceilP : α → Nat
  floorP : α → Nat
  -- Period positivity
  period_pos : lt zero period
  -- Additive group laws
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  -- Nat scalar multiplication laws
  nsmul_zero : ∀ a, nsmul 0 a = zero
  nsmul_succ : ∀ n a, nsmul (n + 1) a = add (nsmul n a) a
  -- Order laws
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  -- Universal properties of ceiling and floor in period units
  ceilP_le_iff : ∀ (x : α) (n : Nat), ceilP x ≤ n ↔ le x (nsmul n period)
  le_floorP_iff : ∀ (x : α) (n : Nat), le zero x → (n ≤ floorP x ↔ le (nsmul n period) x)

namespace OrderedPeriodModel

variable {α : Type} (M : OrderedPeriodModel α)

-- Basic derived order & algebra lemmas

theorem lt_of_lt_of_le {a b c : α} (hab : M.lt a b) (hbc : M.le b c) : M.lt a c := by
  rw [M.lt_iff_le_not_le] at hab ⊢
  exact ⟨M.le_trans a b c hab.1 hbc, fun hca => hab.2 (M.le_trans b c a hbc hca)⟩

theorem lt_of_le_of_lt {a b c : α} (hab : M.le a b) (hbc : M.lt b c) : M.lt a c := by
  rw [M.lt_iff_le_not_le] at hbc ⊢
  exact ⟨M.le_trans a b c hab hbc.1, fun hca => hbc.2 (M.le_trans c a b hca hab)⟩

theorem le_of_lt {a b : α} (h : M.lt a b) : M.le a b :=
  ((M.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : α} (h : M.lt a b) : ¬ M.le b a :=
  ((M.lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : α} (h : ¬ M.le b a) : M.lt a b := by
  rw [M.lt_iff_le_not_le]
  cases M.le_total a b with
  | inl hab => exact ⟨hab, h⟩
  | inr hba => exact absurd hba h

theorem lt_irrefl (a : α) : ¬ M.lt a a := fun h =>
  ((M.lt_iff_le_not_le a a).mp h).2 (M.le_refl a)

theorem lt_trans {a b c : α} (hab : M.lt a b) (hbc : M.lt b c) : M.lt a c :=
  M.lt_of_lt_of_le hab (M.le_of_lt hbc)

theorem add_le_add_right {a b : α} (c : α) (h : M.le a b) : M.le (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left a b c h

theorem add_le_add {a b c d : α} (hab : M.le a b) (hcd : M.le c d) :
    M.le (M.add a c) (M.add b d) :=
  M.le_trans _ _ _ (M.add_le_add_right c hab) (M.add_le_add_left c d b hcd)

theorem add_lt_add_left {a b : α} (c : α) (h : M.lt a b) : M.lt (M.add c a) (M.add c b) := by
  rw [M.lt_iff_le_not_le] at h ⊢
  refine ⟨M.add_le_add_left a b c h.1, fun hba => h.2 ?_⟩
  have h1 := M.add_le_add_left (M.add c b) (M.add c a) (M.neg c) hba
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg c) c, M.add_neg_cancel,
      M.zero_add, M.zero_add] at h1
  exact h1

theorem add_lt_add_right {a b : α} (c : α) (h : M.lt a b) : M.lt (M.add a c) (M.add b c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_lt_add_left c h

theorem le_sub_iff_add_le {a b c : α} : M.le a (M.sub b c) ↔ M.le (M.add a c) b := by
  constructor
  · intro h
    rw [M.sub_eq_add_neg] at h
    have h1 := M.add_le_add_right c h
    rw [M.add_assoc, M.add_comm (M.neg c) c, M.add_neg_cancel, M.add_zero] at h1
    exact h1
  · intro h
    rw [M.sub_eq_add_neg]
    have h1 := M.add_le_add_right (M.neg c) h
    rw [M.add_assoc, M.add_neg_cancel, M.add_zero] at h1
    exact h1

theorem sub_le_iff_le_add {a b c : α} : M.le (M.sub a b) c ↔ M.le a (M.add c b) := by
  constructor
  · intro h
    rw [M.sub_eq_add_neg] at h
    have h1 := M.add_le_add_right b h
    rw [M.add_assoc, M.add_comm (M.neg b) b, M.add_neg_cancel, M.add_zero] at h1
    exact h1
  · intro h
    rw [M.sub_eq_add_neg]
    have h1 := M.add_le_add_right (M.neg b) h
    rw [M.add_assoc, M.add_neg_cancel, M.add_zero] at h1
    exact h1

theorem add_sub_cancel (a b : α) : M.sub (M.add a b) b = a := by
  rw [M.sub_eq_add_neg, M.add_assoc, M.add_neg_cancel, M.add_zero]

theorem sub_add_cancel (a b : α) : M.add (M.sub a b) b = a := by
  rw [M.sub_eq_add_neg, M.add_assoc, M.add_comm (M.neg b) b, M.add_neg_cancel, M.add_zero]

theorem nsmul_zero_val (n : Nat) : M.nsmul n M.zero = M.zero := by
  induction n with
  | zero => exact M.nsmul_zero M.zero
  | succ k ih => rw [M.nsmul_succ, ih, M.add_zero]

theorem nsmul_one (a : α) : M.nsmul 1 a = a := by
  rw [M.nsmul_succ, M.nsmul_zero, M.zero_add]

theorem nsmul_two (a : α) : M.nsmul 2 a = M.add a a := by
  rw [M.nsmul_succ, M.nsmul_one]

theorem nsmul_add (m n : Nat) (a : α) :
    M.nsmul (m + n) a = M.add (M.nsmul m a) (M.nsmul n a) := by
  induction n with
  | zero => rw [Nat.add_zero, M.nsmul_zero, M.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, M.nsmul_succ, ih, M.nsmul_succ, M.add_assoc]

theorem nsmul_le_nsmul_of_nonneg {a : α} (ha : M.le M.zero a) {m n : Nat} (hmn : m ≤ n) :
    M.le (M.nsmul m a) (M.nsmul n a) := by
  induction hmn with
  | refl => exact M.le_refl _
  | @step k _ ih =>
    have hstep : M.le (M.nsmul k a) (M.add (M.nsmul k a) a) := by
      have h := M.add_le_add_left M.zero a (M.nsmul k a) ha
      rw [M.add_zero] at h
      exact h
    rw [M.nsmul_succ]
    exact M.le_trans _ _ _ ih hstep

theorem nsmul_le_of_le (n : Nat) {a b : α} (hab : M.le a b) :
    M.le (M.nsmul n a) (M.nsmul n b) := by
  induction n with
  | zero => rw [M.nsmul_zero, M.nsmul_zero]; exact M.le_refl _
  | succ k ih =>
    rw [M.nsmul_succ, M.nsmul_succ]
    exact M.add_le_add ih hab

theorem nsmul_add_distrib (n : Nat) (a b : α) :
    M.nsmul n (M.add a b) = M.add (M.nsmul n a) (M.nsmul n b) := by
  induction n with
  | zero => rw [M.nsmul_zero, M.nsmul_zero, M.nsmul_zero, M.zero_add]
  | succ k ih =>
    rw [M.nsmul_succ, M.nsmul_succ, M.nsmul_succ, ih]
    rw [M.add_assoc (M.nsmul k a) (M.nsmul k b) (M.add a b),
        M.add_comm (M.nsmul k b) (M.add a b),
        M.add_assoc a b (M.nsmul k b),
        M.add_comm b (M.nsmul k b),
        ← M.add_assoc (M.nsmul k a) a (M.add (M.nsmul k b) b)]

theorem floorP_lt_iff {x : α} {n : Nat} (hx : M.le M.zero x) :
    M.floorP x < n ↔ M.lt x (M.nsmul n M.period) := by
  constructor
  · intro hlt
    apply M.lt_of_not_le
    intro hle
    have hge := (M.le_floorP_iff x n hx).mpr hle
    omega
  · intro hlt
    match Nat.lt_or_ge (M.floorP x) n with
    | Or.inl h => exact h
    | Or.inr hle =>
      have hle' := (M.le_floorP_iff x n hx).mp hle
      exact absurd hle' (M.not_le_of_lt hlt)

-- ============================================================================
-- Section 1: Exact Action-Memory Diamond (Theorem 3.1 & Corollary 3.2)
-- ============================================================================

/-- Feasibility predicate for `B > 0` (Theorem 3.1, Eq. (5)):
    `d >= r` and `2*B <= A <= d*T - 2*B`. -/
def DiamondFeasible (r d : Nat) (B A : α) : Prop :=
  r ≤ d ∧ M.le (M.nsmul 2 B) A ∧ M.le A (M.sub (M.nsmul d M.period) (M.nsmul 2 B))

/-- Closed-form minimum degree `d_min(A) = max(r, ceil((A + 2B) / T))` (Corollary 3.2). -/
def dMin (r : Nat) (B A : α) : Nat :=
  Nat.max r (M.ceilP (M.add A (M.nsmul 2 B)))

/-- Theorem 3.1 / Corollary 3.2 equivalence:
    For `2B <= A`, `(A, d)` lies in the Action-Memory Diamond iff `d >= d_min(A)`. -/
theorem diamond_iff_dMin (r d : Nat) (B A : α) (hA : M.le (M.nsmul 2 B) A) :
    M.DiamondFeasible r d B A ↔ M.dMin r B A ≤ d := by
  unfold DiamondFeasible dMin
  constructor
  · rintro ⟨hr, _, hup⟩
    have hsum : M.le (M.add A (M.nsmul 2 B)) (M.nsmul d M.period) :=
      M.le_sub_iff_add_le.mp hup
    have hceil : M.ceilP (M.add A (M.nsmul 2 B)) ≤ d :=
      (M.ceilP_le_iff _ d).mpr hsum
    exact Nat.max_le.mpr ⟨hr, hceil⟩
  · intro hd
    rcases Nat.max_le.mp hd with ⟨hr, hceil⟩
    have hsum : M.le (M.add A (M.nsmul 2 B)) (M.nsmul d M.period) :=
      (M.ceilP_le_iff _ d).mp hceil
    have hup : M.le A (M.sub (M.nsmul d M.period) (M.nsmul 2 B)) :=
      M.le_sub_iff_add_le.mpr hsum
    exact ⟨hr, hA, hup⟩

/-- Monotonicity in degree budget (Section 6 nesting of intervals `[2B, nT - 2B]`). -/
theorem diamond_monotone_degree {r n d : Nat} {B A : α}
    (hnd : n ≤ d) (h : M.DiamondFeasible r n B A) : M.DiamondFeasible r d B A := by
  rcases h with ⟨hrn, hlow, hup⟩
  refine ⟨Nat.le_trans hrn hnd, hlow, ?_⟩
  have hT := M.nsmul_le_nsmul_of_nonneg (M.le_of_lt M.period_pos) hnd
  rw [M.le_sub_iff_add_le] at hup ⊢
  exact M.le_trans _ _ _ hup hT

/-- Section 7: Collapsed orthogonal diamond.
    When all `r` positive angles equal `pi/2` (`4*B = r*T`) and `d = r`,
    both faces coincide and force `2*A = r*T` (i.e., `A = pi*r`). -/
theorem diamond_collapsed_orthogonal {r : Nat} {B A : α}
    (horth : M.nsmul 4 B = M.nsmul r M.period)
    (hfeas : M.DiamondFeasible r r B A) :
    M.nsmul 2 A = M.nsmul r M.period := by
  rcases hfeas with ⟨_, hlow, hup⟩
  have hup' : M.le (M.add A (M.nsmul 2 B)) (M.nsmul r M.period) :=
    M.le_sub_iff_add_le.mp hup
  have h4 : M.nsmul 4 B = M.add (M.nsmul 2 B) (M.nsmul 2 B) := M.nsmul_add 2 2 B
  have hA_le_2B : M.le A (M.nsmul 2 B) := by
    rw [← horth, h4] at hup'
    have hsub := M.add_le_add_right (M.neg (M.nsmul 2 B)) hup'
    rw [M.add_assoc, M.add_neg_cancel, M.add_zero,
        M.add_assoc, M.add_neg_cancel, M.add_zero] at hsub
    exact hsub
  have hA_eq : A = M.nsmul 2 B := M.le_antisymm _ _ hA_le_2B hlow
  rw [hA_eq, M.nsmul_two, ← h4, horth]

-- ============================================================================
-- Section 2: Discontinuous B = 0 Region & Topological Jump (Eq. (6))
-- ============================================================================

/-- Feasibility predicate for `B = 0` (Theorem 3.1, Eq. (6)):
    either `A = 0` (allowed for all `d >= 0`, in particular `d = 0`),
    or `d >= 1` and `0 < A < d * T`. -/
def BZeroFeasible (d : Nat) (A : α) : Prop :=
  A = M.zero ∨ (1 ≤ d ∧ M.lt M.zero A ∧ M.lt A (M.nsmul d M.period))

/-- Closed-form minimum degree for `B = 0` (Corollary 3.2). -/
def dMinBZero (A : α) : Nat :=
  match M.decLt M.zero A with
  | isTrue _ => M.floorP A + 1
  | isFalse _ => 0

/-- Exact equivalence for `B = 0` and `A >= 0`. -/
theorem bZero_iff_dMin (d : Nat) (A : α) (hA0 : M.le M.zero A) :
    M.BZeroFeasible d A ↔ M.dMinBZero A ≤ d := by
  unfold BZeroFeasible dMinBZero
  cases M.decLt M.zero A with
  | isTrue hpos =>
    dsimp only
    constructor
    · intro h
      cases h with
      | inl heq => rw [heq] at hpos; exact absurd hpos (M.lt_irrefl _)
      | inr hgt =>
        have hlt : M.floorP A < d := (M.floorP_lt_iff hA0).mpr hgt.2.2
        omega
    · intro hd
      right
      refine ⟨by omega, hpos, ?_⟩
      exact (M.floorP_lt_iff hA0).mp (by omega)
  | isFalse hnot =>
    dsimp only
    have hAeq : A = M.zero := by
      apply M.le_antisymm _ _ _ hA0
      match M.decLe A M.zero with
      | isTrue hle => exact hle
      | isFalse hnotle => exact absurd (M.lt_of_not_le hnotle) hnot
    constructor
    · intro _; exact Nat.zero_le d
    · intro _; left; exact hAeq

/-- Open upper endpoint for `B = 0`: `A = d * T` is never feasible when `d >= 1`. -/
theorem bZero_open_upper_strict (d : Nat) (hd : 1 ≤ d) :
    ¬ M.BZeroFeasible d (M.nsmul d M.period) := by
  intro h
  cases h with
  | inl heq =>
    have hpos : M.lt M.zero (M.nsmul d M.period) := by
      have h1 : M.le (M.nsmul 1 M.period) (M.nsmul d M.period) :=
        M.nsmul_le_nsmul_of_nonneg (M.le_of_lt M.period_pos) hd
      rw [M.nsmul_one] at h1
      exact M.lt_of_lt_of_le M.period_pos h1
    rw [heq] at hpos
    exact M.lt_irrefl _ hpos
  | inr hgt =>
    exact M.lt_irrefl _ hgt.2.2

/-- Topological jump at zero motion (Section 7):
    For every `r >= 1` and arbitrarily small `B > 0`, `dMin r B (2B) >= 1`,
    whereas `(B = 0, A = 0)` is feasible at `d = 0`. -/
theorem topological_jump_at_zero_motion (r : Nat) (hr : 1 ≤ r) (B : α) :
    1 ≤ M.dMin r B (M.nsmul 2 B) ∧ M.BZeroFeasible 0 M.zero := by
  constructor
  · unfold dMin
    exact Nat.le_trans hr (Nat.le_max_left _ _)
  · left; rfl

/-- Unconditional strict upper bound for any `A > 0` regardless of whether `B > 0` or `B = 0`:
    both regimes force `A < d * T` and therefore `floorP A + 1 <= d`. -/
theorem unconditional_strict_upper_bound {r d : Nat} {B A : α}
    (hA : M.lt M.zero A)
    (h : (M.lt M.zero B ∧ M.DiamondFeasible r d B A) ∨ M.BZeroFeasible d A) :
    M.lt A (M.nsmul d M.period) ∧ M.floorP A + 1 ≤ d := by
  have hlt : M.lt A (M.nsmul d M.period) := by
    cases h with
    | inl hpos =>
      rcases hpos with ⟨hB, _, _, hup⟩
      have h2Bpos : M.lt M.zero (M.nsmul 2 B) := by
        rw [M.nsmul_two]
        have h1 := M.add_lt_add_right B hB
        rw [M.zero_add] at h1
        exact M.lt_trans hB h1
      have hsum := M.le_sub_iff_add_le.mp hup
      have hA_lt_sum : M.lt A (M.add A (M.nsmul 2 B)) := by
        have h1 := M.add_lt_add_left A h2Bpos
        rw [M.add_zero] at h1
        exact h1
      exact M.lt_of_lt_of_le hA_lt_sum hsum
    | inr hzero =>
      cases hzero with
      | inl heq => rw [heq] at hA; exact absurd hA (M.lt_irrefl _)
      | inr hgt => exact hgt.2.2
  have hfl : M.floorP A < d := (M.floorP_lt_iff (M.le_of_lt hA)).mpr hlt
  exact ⟨hlt, by omega⟩

-- ============================================================================
-- Section 3: Explicit Minkowski-Sum Greedy Compiler (Remark 6.1)
-- ============================================================================

def listSum : List α → α
  | [] => M.zero
  | x :: xs => M.add x (listSum xs)

def minVal (a b : α) : α :=
  match M.decLe a b with
  | isTrue _ => a
  | isFalse _ => b

theorem minVal_le_left (a b : α) : M.le (M.minVal a b) a := by
  unfold minVal
  cases M.decLe a b with
  | isTrue _ => exact M.le_refl a
  | isFalse h => exact M.le_of_lt (M.lt_of_not_le h)

theorem minVal_le_right (a b : α) : M.le (M.minVal a b) b := by
  unfold minVal
  cases M.decLe a b with
  | isTrue h => exact h
  | isFalse _ => exact M.le_refl b

theorem le_minVal {c a b : α} (ha : M.le c a) (hb : M.le c b) : M.le c (M.minVal a b) := by
  unfold minVal
  cases M.decLe a b with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

/-- Remark 6.1 greedy surplus allocator:
    Starts each gate `i` at its lower phase `2 * alpha_i` and greedily adds
    `min(surplus, T - 4 * alpha_i)` up to gate capacity `T - 4 * alpha_i`. -/
def greedyAllocate : List α → α → List α
  | [], _ => []
  | a :: as, surplus =>
    let cap := M.sub M.period (M.nsmul 4 a)
    let take := M.minVal surplus cap
    M.add (M.nsmul 2 a) take :: greedyAllocate as (M.sub surplus take)

theorem greedyAllocate_length (as : List α) (surplus : α) :
    (M.greedyAllocate as surplus).length = as.length := by
  induction as generalizing surplus with
  | nil => rfl
  | cons a tl ih => simp [greedyAllocate, ih]

/-- Every allocated gate phase lies in `[2*alpha_i, T - 2*alpha_i]`. -/
def GatesValid : List α → List α → Prop
  | [], [] => True
  | a :: as, d :: ds =>
      M.le (M.nsmul 2 a) d ∧ M.le d (M.sub M.period (M.nsmul 2 a)) ∧ GatesValid as ds
  | _, _ => False

/-- Each gate angle increment satisfies `4 * alpha_i <= T` (i.e. `alpha_i <= pi/2`). -/
def AnglesAdmissible : List α → Prop
  | [] => True
  | a :: as => M.le (M.nsmul 4 a) M.period ∧ AnglesAdmissible as

/-- Core inductive soundness theorem for Remark 6.1's greedy compiler. -/
theorem greedyAllocate_sound (as : List α) (surplus : α)
    (hadm : M.AnglesAdmissible as)
    (hs0 : M.le M.zero surplus)
    (hsc : M.le surplus (M.sub (M.nsmul as.length M.period) (M.nsmul 4 (M.listSum as)))) :
    M.GatesValid as (M.greedyAllocate as surplus) ∧
    M.listSum (M.greedyAllocate as surplus) = M.add (M.nsmul 2 (M.listSum as)) surplus := by
  induction as generalizing surplus with
  | nil =>
    simp only [greedyAllocate, GatesValid, listSum, List.length_nil] at hsc ⊢
    rw [M.nsmul_zero, M.nsmul_zero_val 4] at hsc
    rw [M.nsmul_zero_val 2, M.zero_add]
    have hsub0 : M.sub M.zero M.zero = M.zero := by
      rw [M.sub_eq_add_neg, M.add_neg_cancel]
    rw [hsub0] at hsc
    have hs_eq : surplus = M.zero := M.le_antisymm _ _ hsc hs0
    exact ⟨trivial, hs_eq.symm⟩
  | cons a tl ih =>
    rcases hadm with ⟨ha4, htl_adm⟩
    simp only [greedyAllocate, GatesValid, listSum, List.length_cons] at hsc ⊢
    let cap := M.sub M.period (M.nsmul 4 a)
    let take := M.minVal surplus cap
    have hcap0 : M.le M.zero cap := by
      show M.le M.zero (M.sub M.period (M.nsmul 4 a))
      rw [M.le_sub_iff_add_le, M.zero_add]
      exact ha4
    have htake0 : M.le M.zero take := M.le_minVal hs0 hcap0
    have htake_le_s : M.le take surplus := M.minVal_le_left surplus cap
    have htake_le_cap : M.le take cap := M.minVal_le_right surplus cap
    have hrem0 : M.le M.zero (M.sub surplus take) := by
      rw [M.le_sub_iff_add_le, M.zero_add]
      exact htake_le_s
    have hrem_le : M.le (M.sub surplus take)
        (M.sub (M.nsmul tl.length M.period) (M.nsmul 4 (M.listSum tl))) := by
      dsimp only [take, minVal]
      cases M.decLe surplus cap with
      | isTrue _ =>
        have hrem_eq : M.sub surplus surplus = M.zero := by
          rw [M.sub_eq_add_neg, M.add_neg_cancel]
        rw [hrem_eq]
        clear ih hsc hs0 htake0 htake_le_s htake_le_cap hrem0 hrem_eq
        induction tl with
        | nil =>
          simp only [List.length_nil, listSum]
          rw [M.nsmul_zero, M.nsmul_zero_val 4, M.sub_eq_add_neg, M.add_neg_cancel]
          exact M.le_refl _
        | cons b bs ih2 =>
          rcases htl_adm with ⟨hb4, hbs⟩
          have ih_bs := ih2 hbs
          simp only [List.length_cons, listSum]
          rw [M.nsmul_succ, M.nsmul_add_distrib, M.le_sub_iff_add_le, M.zero_add]
          rw [M.le_sub_iff_add_le, M.zero_add] at ih_bs
          rw [M.add_comm (M.nsmul 4 b) (M.nsmul 4 (M.listSum bs))]
          exact M.add_le_add ih_bs hb4
      | isFalse _ =>
        rw [M.sub_le_iff_le_add]
        have heq_cap : M.add (M.sub (M.nsmul tl.length M.period) (M.nsmul 4 (M.listSum tl))) cap =
            M.sub (M.nsmul (tl.length + 1) M.period) (M.nsmul 4 (M.add a (M.listSum tl))) := by
          show M.add (M.sub (M.nsmul tl.length M.period) (M.nsmul 4 (M.listSum tl)))
                (M.sub M.period (M.nsmul 4 a)) = _
          have hadd : ∀ x y z : α, M.add x z = M.add y z → x = y := by
            intro x y z hxyz
            have h1 := congrArg (fun w => M.sub w z) hxyz
            rw [M.add_sub_cancel, M.add_sub_cancel] at h1
            exact h1
          apply hadd _ _ (M.nsmul 4 (M.add a (M.listSum tl)))
          rw [M.sub_add_cancel, M.nsmul_add_distrib, M.nsmul_succ tl.length M.period]
          rw [M.add_assoc,
              ← M.add_assoc (M.sub M.period (M.nsmul 4 a)) (M.nsmul 4 a) (M.nsmul 4 (M.listSum tl)),
              M.sub_add_cancel,
              M.add_comm M.period (M.nsmul 4 (M.listSum tl)),
              ← M.add_assoc,
              M.sub_add_cancel]
        rw [heq_cap]
        exact hsc
    rcases ih (M.sub surplus take) htl_adm hrem0 hrem_le with ⟨hvalid_tl, hsum_tl⟩
    refine ⟨⟨?_, ?_, hvalid_tl⟩, ?_⟩
    · have h := M.add_le_add_left M.zero take (M.nsmul 2 a) htake0
      rw [M.add_zero] at h
      exact h
    · rw [M.le_sub_iff_add_le]
      have h1 := M.add_le_add_left take cap (M.nsmul 4 a) htake_le_cap
      have hcap_cancel : M.add (M.nsmul 4 a) cap = M.period := by
        show M.add (M.nsmul 4 a) (M.sub M.period (M.nsmul 4 a)) = M.period
        rw [M.add_comm, M.sub_add_cancel]
      rw [hcap_cancel] at h1
      have h4eq : M.add (M.add (M.nsmul 2 a) take) (M.nsmul 2 a) = M.add (M.nsmul 4 a) take := by
        rw [M.add_comm (M.nsmul 2 a) take, M.add_assoc,
            M.add_comm take (M.add (M.nsmul 2 a) (M.nsmul 2 a)),
            ← M.nsmul_add 2 2 a]
      rw [h4eq]
      exact h1
    · rw [hsum_tl, M.nsmul_add_distrib]
      have hcancel : M.add take (M.sub surplus take) = surplus := by
        rw [M.add_comm, M.sub_add_cancel]
      rw [M.add_assoc (M.nsmul 2 a) take,
          ← M.add_assoc take (M.nsmul 2 (M.listSum tl)) (M.sub surplus take),
          M.add_comm take (M.nsmul 2 (M.listSum tl)),
          M.add_assoc (M.nsmul 2 (M.listSum tl)) take (M.sub surplus take),
          hcancel,
          ← M.add_assoc]

/-- Corollary: Given admissible angles summing to `B` and any `A` in `[2B, nT - 2B]`,
    `greedyAllocate` produces valid gate phases summing exactly to `A`. -/
theorem minkowski_compiler_attains (as : List α) (A : α)
    (hadm : M.AnglesAdmissible as)
    (hlow : M.le (M.nsmul 2 (M.listSum as)) A)
    (hup : M.le A (M.sub (M.nsmul as.length M.period) (M.nsmul 2 (M.listSum as)))) :
    let δs := M.greedyAllocate as (M.sub A (M.nsmul 2 (M.listSum as)))
    δs.length = as.length ∧ M.GatesValid as δs ∧ M.listSum δs = A := by
  let B := M.listSum as
  let surplus := M.sub A (M.nsmul 2 B)
  have hs0 : M.le M.zero surplus := by
    show M.le M.zero (M.sub A (M.nsmul 2 B))
    rw [M.le_sub_iff_add_le, M.zero_add]
    exact hlow
  have hsc : M.le surplus (M.sub (M.nsmul as.length M.period) (M.nsmul 4 B)) := by
    show M.le (M.sub A (M.nsmul 2 B)) (M.sub (M.nsmul as.length M.period) (M.nsmul 4 B))
    rw [M.le_sub_iff_add_le]
    have h1 : M.le (M.add A (M.nsmul 2 B)) (M.nsmul as.length M.period) :=
      M.le_sub_iff_add_le.mp hup
    have h2 : M.add (M.sub A (M.nsmul 2 B)) (M.nsmul 4 B) = M.add A (M.nsmul 2 B) := by
      rw [M.nsmul_add 2 2 B, ← M.add_assoc, M.sub_add_cancel]
    rw [h2]
    exact h1
  rcases M.greedyAllocate_sound as surplus hadm hs0 hsc with ⟨hvalid, hsum⟩
  refine ⟨M.greedyAllocate_length as surplus, hvalid, ?_⟩
  rw [hsum, M.add_comm, M.sub_add_cancel]

-- ============================================================================
-- Section 4: Fail-Closed Noisy Degree Certificate (Corollary 8.1)
-- ============================================================================

def posCount : List α → Nat
  | [] => 0
  | x :: xs =>
    (match M.decLt M.zero x with | isTrue _ => 1 | isFalse _ => 0) + posCount xs

/-- Pointwise valid non-negative lower bounds: `0 <= beta_lb_j <= beta_j` (Corollary 8.1). -/
def PointwiseLowerBounds : List α → List α → Prop
  | [], [] => True
  | lb :: lbs, b :: bs =>
      M.le M.zero lb ∧ M.le lb b ∧ PointwiseLowerBounds lbs bs
  | _, _ => False

theorem noisy_angle_bounds_monotone {lbs bs : List α}
    (h : M.PointwiseLowerBounds lbs bs) :
    M.le M.zero (M.listSum lbs) ∧
    M.le (M.listSum lbs) (M.listSum bs) ∧
    M.posCount lbs ≤ M.posCount bs := by
  induction lbs generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨M.le_refl _, M.le_refl _, Nat.le_refl 0⟩
    | cons _ _ => exact False.elim h
  | cons lb ltl ih =>
    cases bs with
    | nil => exact False.elim h
    | cons b btl =>
      rcases h with ⟨hlb0, hlb_le, htl⟩
      rcases ih htl with ⟨hsum0, hsum_le, hcnt⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [listSum]
        have h1 := M.add_le_add hlb0 hsum0
        rw [M.zero_add] at h1
        exact h1
      · simp only [listSum]
        exact M.add_le_add hlb_le hsum_le
      · simp only [posCount]
        cases M.decLt M.zero lb with
        | isTrue hpos =>
          have hbpos : M.lt M.zero b := M.lt_of_lt_of_le hpos hlb_le
          cases M.decLt M.zero b with
          | isTrue _ => dsimp only; omega
          | isFalse hnb => exact absurd hbpos hnb
        | isFalse _ =>
          cases M.decLt M.zero b <;> (dsimp only; omega)

/-- Corollary 8.1 (Soundness of one-sided noisy degree certificate):
    Under explicit `0 <= beta_lb_j <= beta_j` and `A_lb <= A`,
    every compatible rational inner model obeys `d >= max(r_lb, ceil((A_lb + 2 B_lb) / T))`. -/
theorem noisy_degree_certificate_sound {lbs bs : List α} {d : Nat} {A_lb A : α}
    (hbounds : M.PointwiseLowerBounds lbs bs)
    (hAl : M.le A_lb A)
    (hfeas : M.DiamondFeasible (M.posCount bs) d (M.listSum bs) A) :
    M.dMin (M.posCount lbs) (M.listSum lbs) A_lb ≤ d := by
  rcases M.noisy_angle_bounds_monotone hbounds with ⟨_, hB_le, hr_le⟩
  rcases hfeas with ⟨hrd, _, hup⟩
  unfold dMin
  have hsum : M.le (M.add A (M.nsmul 2 (M.listSum bs))) (M.nsmul d M.period) :=
    M.le_sub_iff_add_le.mp hup
  have h2B_le : M.le (M.nsmul 2 (M.listSum lbs)) (M.nsmul 2 (M.listSum bs)) :=
    M.nsmul_le_of_le 2 hB_le
  have hlow_sum : M.le (M.add A_lb (M.nsmul 2 (M.listSum lbs)))
                       (M.add A (M.nsmul 2 (M.listSum bs))) :=
    M.add_le_add hAl h2B_le
  have hceil : M.ceilP (M.add A_lb (M.nsmul 2 (M.listSum lbs))) ≤ d :=
    (M.ceilP_le_iff _ d).mpr (M.le_trans _ _ _ hlow_sum hsum)
  exact Nat.max_le.mpr ⟨Nat.le_trans hr_le hrd, hceil⟩

/-- Corollary 8.1 (Soundness of one-sided degree falsifier):
    If `A_ub < 2*B_lb` or `A_lb > d*T - 2*B_lb`, degree `d` is impossible. -/
theorem noisy_degree_falsifier_sound {lbs bs : List α} {d : Nat} {A_lb A A_ub : α}
    (hbounds : M.PointwiseLowerBounds lbs bs)
    (hAl : M.le A_lb A)
    (hAu : M.le A A_ub)
    (hfals : M.lt A_ub (M.nsmul 2 (M.listSum lbs)) ∨
             M.lt (M.sub (M.nsmul d M.period) (M.nsmul 2 (M.listSum lbs))) A_lb) :
    ¬ M.DiamondFeasible (M.posCount bs) d (M.listSum bs) A := by
  intro hfeas
  rcases M.noisy_angle_bounds_monotone hbounds with ⟨_, hB_le, _⟩
  rcases hfeas with ⟨_, hlow, hup⟩
  have h2B_le : M.le (M.nsmul 2 (M.listSum lbs)) (M.nsmul 2 (M.listSum bs)) :=
    M.nsmul_le_of_le 2 hB_le
  cases hfals with
  | inl htoo_small =>
    have h1 : M.le (M.nsmul 2 (M.listSum lbs)) A_ub :=
      M.le_trans _ _ _ (M.le_trans _ _ _ h2B_le hlow) hAu
    exact M.not_le_of_lt htoo_small h1
  | inr htoo_large =>
    have hsum : M.le (M.add A (M.nsmul 2 (M.listSum bs))) (M.nsmul d M.period) :=
      M.le_sub_iff_add_le.mp hup
    have hlow_sum : M.le (M.add A_lb (M.nsmul 2 (M.listSum lbs))) (M.nsmul d M.period) :=
      M.le_trans _ _ _ (M.add_le_add hAl h2B_le) hsum
    have hA_lb_le : M.le A_lb (M.sub (M.nsmul d M.period) (M.nsmul 2 (M.listSum lbs))) :=
      M.le_sub_iff_add_le.mpr hlow_sum
    exact M.not_le_of_lt htoo_large hA_lb_le

end OrderedPeriodModel

-- ============================================================================
-- Section 5: Constructive Consistency Witness (Int Period Model, zero axioms)
-- ============================================================================

/-- Constructive instantiation of `OrderedPeriodModel Int` for any `T > 0`.
    Proves all hypotheses of `OrderedPeriodModel` are jointly satisfiable. -/
def intPeriodModel (T : Int) (hT : 0 < T) : OrderedPeriodModel Int where
  zero := 0
  add := (· + ·)
  sub := (· - ·)
  neg := (- ·)
  le := (· ≤ ·)
  lt := (· < ·)
  decLe := inferInstance
  decLt := inferInstance
  nsmul := fun n x => (n : Int) * x
  period := T
  ceilP := fun x => if x ≤ 0 then 0 else ((x - 1) / T + 1).toNat
  floorP := fun x => (x / T).toNat
  period_pos := hT
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  add_neg_cancel := Int.add_right_neg
  nsmul_zero := fun a => by simp
  nsmul_succ := fun n a => by
    show ((n + 1 : Nat) : Int) * a = (n : Int) * a + a
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  le_antisymm := fun _ _ => Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun a b c h => by omega
  ceilP_le_iff := fun x n => by
    split
    · next hx =>
      constructor
      · intro _
        have h0 : (0 : Int) ≤ (n : Int) * T := Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
        omega
      · intro _; exact Nat.zero_le n
    · next hx =>
      have hxpos : 1 ≤ x := by omega
      have hdiv_nonneg : 0 ≤ (x - 1) / T := Int.ediv_nonneg (by omega) (by omega)
      constructor
      · intro hle
        have hle' : (x - 1) / T + 1 ≤ (n : Int) := by omega
        have hq : (x - 1) < ((x - 1) / T + 1) * T := by
          have hmod := Int.emod_lt_of_pos (x - 1) hT
          have hdecomp := Int.mul_ediv_add_emod (x - 1) T
          have hmul : ((x - 1) / T + 1) * T = T * ((x - 1) / T) + T := by
            rw [Int.add_mul, Int.one_mul, Int.mul_comm]
          omega
        have hmul_le : ((x - 1) / T + 1) * T ≤ (n : Int) * T :=
          Int.mul_le_mul_of_nonneg_right hle' (by omega)
        omega
      · intro hle
        have hle1 : x - 1 < (n : Int) * T := by omega
        have hlt : (x - 1) / T < (n : Int) := by
          by_cases h : (x - 1) / T < (n : Int)
          · exact h
          · have hge' : (n : Int) ≤ (x - 1) / T := by omega
            have hmul : (n : Int) * T ≤ ((x - 1) / T) * T :=
              Int.mul_le_mul_of_nonneg_right hge' (by omega)
            have hdecomp := Int.mul_ediv_add_emod (x - 1) T
            have hmod0 : 0 ≤ (x - 1) % T := Int.emod_nonneg (x - 1) (by omega)
            have hcomm : T * ((x - 1) / T) = ((x - 1) / T) * T := Int.mul_comm _ _
            omega
        omega
  le_floorP_iff := fun x n hx => by
    have hdiv_nonneg : 0 ≤ x / T := Int.ediv_nonneg hx (by omega)
    constructor
    · intro hle
      have hle' : (n : Int) ≤ x / T := by omega
      have hmul : (n : Int) * T ≤ (x / T) * T :=
        Int.mul_le_mul_of_nonneg_right hle' (by omega)
      have hdecomp := Int.mul_ediv_add_emod x T
      have hmod0 : 0 ≤ x % T := Int.emod_nonneg x (by omega)
      have hcomm : T * (x / T) = (x / T) * T := Int.mul_comm _ _
      omega
    · intro hle
      have hge : (n : Int) ≤ x / T := by
        by_cases h : (n : Int) ≤ x / T
        · exact h
        · have hlt' : x / T + 1 ≤ (n : Int) := by omega
          have hmul : (x / T + 1) * T ≤ (n : Int) * T :=
            Int.mul_le_mul_of_nonneg_right hlt' (by omega)
          have hdecomp := Int.mul_ediv_add_emod x T
          have hmod := Int.emod_lt_of_pos x hT
          have hmul2 : (x / T + 1) * T = T * (x / T) + T := by
            rw [Int.add_mul, Int.one_mul, Int.mul_comm]
          omega
      omega

end ActionMemoryDiamond
