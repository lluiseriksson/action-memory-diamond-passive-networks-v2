# The Action–Memory Diamond: Exact Resource Regions for Passive Matrix Networks (v2)

Formal verification, AST-audited zero-float symbolic verifier, numerical campaign, and LaTeX source for:

> **Lluis Eriksson**, *The Action–Memory Diamond: Exact Resource Regions for Passive Matrix Networks* (v2, 5 December 2026)  
> Canonical AIRR.SCIENCE record: <https://airr.science/papers/ARR-2026-1CYF5ZA33T9A2AD6/>  
> Author: Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)

## Summary of Main Results

For an $N \times N$ ($N \ge 1$) finite rational inner transfer matrix $S$ regular on the unit circle $\mathbb{T}$, mapping a $k$-plane $X \in \mathrm{Gr}(k,N)$ ($1 \le k \le N$) to $Y \in \mathrm{Gr}(k,N)$ across a proper frequency arc $I = [\theta_0, \theta_1]$ ($0 < \theta_1 - \theta_0 < 2\pi$) with canonical angles $\beta_1 \ge \dots \ge \beta_k \ge 0$, $B = \sum_j \beta_j$, and $r = \#\{j : \beta_j > 0\}$:

- **Action–Memory Diamond ($B > 0$):** $(A, d)$ is attainable if and only if $d \ge r$ and $2B \le A \le 2\pi d - 2B$, equivalently $d_{\min}(A) = \max\{r, \lceil (A + 2B)/(2\pi) \rceil\}$.
- **Discontinuous $B = 0$ Limit (and trivial $k = 0$):** Attainable actions jump discontinuously to $\{0\}$ for $d = 0$ and $[0, 2\pi d)$ (upper endpoint open) for $d \ge 1$.
- **Closed-Form Compiler:** Normalized rank-one Blaschke–Potapov gates realize every interior and boundary point without optimization.
- **Fail-Closed Noisy Certificates:** Under explicit $0 \le \underline{\beta}_j \le \beta_j$ and $A \in [\underline{A}, \overline{A}]$, one-sided lower degree bounds and falsifiers hold without substituting point estimates.
- **Three-Node Cyclic Pick Obstruction:** Three mutually orthogonal target lines at cube roots of unity $(1, \omega, \omega^2)$ have pairwise minimum degree $1$ but joint minimum degree $2$, witnessed by a Hermitian Pick completion with exact spectrum $(2, 1, 0)$ and gauge-invariant cycle product $P_{01}P_{12}P_{20} = i/(3\sqrt{3})$.

## Repository Structure

```text
lean/
  ActionMemoryDiamond/
    DiamondAlgebra.lean      # Theorem 3.1, Corollary 3.2, B=0 jump, greedy compiler, Corollary 8.1
    PotapovRankBound.lean    # Appendix A.2 rank-one intersection induction
    PickObstruction.lean     # Proposition 9.1 exact Z[sqrt(3), i] spectrum (2,1,0), rank-1 impossibility, witness bound
  AuditAxioms.lean           # #print axioms audit (0 sorry, 0 warnings, 0 native_decide, 0 custom axioms)
src/python/
  verify_action_memory_diamond_v2.py          # AST-audited zero-float exact SymPy/Fraction verifier
  generate_figures_and_numerical_audit.py     # Separated floating-point numerical campaign & vector PDF figures
tests/
  test_action_memory_diamond_v2.py            # pytest -W error test suite
paper/
  paper.tex
  references.bib
  figures/
```

## Reproducing All Checks

### 1. Standalone Zero-Mathlib Lean 4.36.0 Build & Axiom Audit
```bash
cd lean
mkdir -p .build/ActionMemoryDiamond
export LEAN_PATH="$PWD/.build:$LEAN_PATH"
lean -DwarningAsError=true -o .build/ActionMemoryDiamond/DiamondAlgebra.olean ActionMemoryDiamond/DiamondAlgebra.lean
lean -DwarningAsError=true -o .build/ActionMemoryDiamond/PotapovRankBound.olean ActionMemoryDiamond/PotapovRankBound.lean
lean -DwarningAsError=true -o .build/ActionMemoryDiamond/PickObstruction.olean ActionMemoryDiamond/PickObstruction.lean
lean -DwarningAsError=true AuditAxioms.lean
```

### 2. Zero-Float Symbolic Verifier & Pytest Suite
```bash
python src/python/verify_action_memory_diamond_v2.py
pytest -W error -v tests/test_action_memory_diamond_v2.py
```

## License

Code, Lean 4 formalization, and scripts are released under the **MIT License** (see [LICENSE](LICENSE)).
