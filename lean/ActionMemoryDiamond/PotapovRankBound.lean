/-
  ActionMemoryDiamond.PotapovRankBound
  Standalone zero-Mathlib Lean 4.36.0 formalization of Appendix A.2:
    Each rank-one Blaschke-Potapov gate lowers the intersection dimension
    of two k-planes by at most one, so after n gates:
      dim(M_0 ∩ M_n) >= k - n  and  r = k - dim(M_0 ∩ M_n) <= n.
-/

namespace ActionMemoryDiamond

/-- Abstract subspace lattice with finite dimension satisfying the Grassmann
    intersection bound `dim(E ∩ G) + dim F >= dim(E ∩ F) + dim(F ∩ G)`. -/
structure SubspaceDimModel (Sub : Type) where
  inter : Sub → Sub → Sub
  dim : Sub → Nat
  grassmann_inter : ∀ E F G : Sub, dim (inter E G) + dim F ≥ dim (inter E F) + dim (inter F G)
  inter_self : ∀ E : Sub, inter E E = E

namespace SubspaceDimModel

variable {Sub : Type} (S : SubspaceDimModel Sub)

/-- A chain of `n` k-planes `M 0, M 1, ..., M n` where each step lowers the
    adjacent intersection dimension by at most one (`dim(M j ∩ M (j+1)) + 1 >= k`). -/
theorem potapov_chain_intersection_bound (k : Nat) (M : Nat → Sub)
    (hdim : ∀ j, S.dim (M j) = k)
    (hstep : ∀ j, S.dim (S.inter (M j) (M (j + 1))) + 1 ≥ k) :
    ∀ n, S.dim (S.inter (M 0) (M n)) + n ≥ k := by
  intro n
  induction n with
  | zero =>
    rw [S.inter_self, hdim 0]
    omega
  | succ m ih =>
    have hgr := S.grassmann_inter (M 0) (M m) (M (m + 1))
    have hdm := hdim m
    have hst := hstep m
    omega

/-- Corollary (Appendix A.2 / Section 4):
    The number of positive canonical angles `r = k - dim(M 0 ∩ M n)`
    is bounded above by the number `n` of rank-one Blaschke-Potapov factors. -/
theorem potapov_degree_ge_rank (k n : Nat) (M : Nat → Sub)
    (hdim : ∀ j, S.dim (M j) = k)
    (hstep : ∀ j, S.dim (S.inter (M j) (M (j + 1))) + 1 ≥ k) :
    k - S.dim (S.inter (M 0) (M n)) ≤ n := by
  have h := S.potapov_chain_intersection_bound k M hdim hstep n
  omega

end SubspaceDimModel

end ActionMemoryDiamond
