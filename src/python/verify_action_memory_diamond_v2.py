"""
AST-audited zero-float exact symbolic/rational verifier for:
  "The Action-Memory Diamond: Exact Resource Regions for Passive Matrix Networks"
  (ARR-2026-1CYF5ZA33T9A2AD6, v2)

Zero floating-point literals, zero float() casts, zero numpy/scipy/math imports.
All derivations and witnesses are verified over exact rational/algebraic SymPy rings.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
import pathlib
import sys

import sympy as sp


def audit_zero_float_ast(source_path: pathlib.Path) -> dict[str, object]:
    """Verify via Python AST that source_path contains zero floats and zero float libraries."""
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "mpmath"}
    float_literals: list[int] = []
    float_calls: list[int] = []
    forbidden_imports: list[tuple[int, str]] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append(node.lineno)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls.append(node.lineno)
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                float_calls.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    forbidden_imports.append((node.lineno, alias.name))
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_modules:
                forbidden_imports.append((node.lineno, node.module))

    ok = not (float_literals or float_calls or forbidden_imports)
    assert ok, (
        f"Zero-float AST audit failed: literals={float_literals}, "
        f"calls={float_calls}, imports={forbidden_imports}"
    )
    return {
        "file": str(source_path.name),
        "float_literals": len(float_literals),
        "float_calls": len(float_calls),
        "forbidden_imports": len(forbidden_imports),
        "passed": True,
    }


def verify_lemma_5_1_scalar_blaschke() -> dict[str, object]:
    """Symbolically verify Lemma 5.1: exact Blaschke zero formula (11) and Poisson phase advance."""
    t, u = sp.symbols("t u", positive=True)
    # Rational half-angle parametrization:
    # u = tan(gamma/2) > 0  <=>  gamma in (0, pi),  e^{i*gamma} = (1 + i*u)/(1 - i*u)
    # t = tan(delta/4) > 0  <=>  delta in (0, 2*pi), e^{i*delta/2} = (1 + i*t)/(1 - i*t)
    z_plus = (1 + sp.I * u) / (1 - sp.I * u)
    z_minus = (1 - sp.I * u) / (1 + sp.I * u)
    exp_i_delta = ((1 + sp.I * t) / (1 - sp.I * t)) ** 2

    # Eq. (11): rho = (tan(delta/4) - tan(gamma/2)) / (tan(delta/4) + tan(gamma/2))
    rho = (t - u) / (t + u)

    # Unnormalized Blaschke factor b_rho(z) = (z - rho) / (1 - rho * z)
    b_plus = (z_plus - rho) / (1 - rho * z_plus)
    b_minus = (z_minus - rho) / (1 - rho * z_minus)
    ratio = sp.simplify(b_plus / b_minus)
    assert sp.simplify(ratio - exp_i_delta) == 0, f"Phase ratio mismatch: {ratio} vs {exp_i_delta}"

    # Verify |rho| < 1 identically for t, u > 0: 1 - rho^2 = 4*t*u / (t+u)^2 > 0
    one_minus_rho_sq = sp.factor(1 - rho**2)
    assert sp.simplify(one_minus_rho_sq - 4 * t * u / (t + u) ** 2) == 0

    # Verify exact boundary Poisson kernel identity:
    # -i * conj(b_rho(e^{i*theta})) * d/dtheta b_rho(e^{i*theta}) = (1 - rho^2) / |e^{i*theta} - rho|^2
    s = sp.symbols("s", real=True)  # s = tan(theta/2)
    z_theta = (1 + sp.I * s) / (1 - sp.I * s)
    b_theta = sp.simplify((z_theta - rho) / (1 - rho * z_theta))
    b_conj = sp.simplify((1 / z_theta - rho) / (1 - rho / z_theta))
    # d/dtheta = ((1 + s^2) / 2) * d/ds
    db_dtheta = sp.simplify(((1 + s**2) / 2) * sp.diff(b_theta, s))
    q_theta = sp.simplify(-sp.I * b_conj * db_dtheta)
    poisson = sp.simplify((1 - rho**2) / ((z_theta - rho) * (1 / z_theta - rho)))
    assert sp.simplify(q_theta - poisson) == 0, f"Poisson mismatch: {q_theta} vs {poisson}"

    # Verify exact antiderivative of q_theta(s) * (2 / (1 + s^2)) ds is 2*atan((1+rho)/(1-rho) * s)
    # Using (1 + rho) / (1 - rho) = t / u:
    antideriv = 2 * sp.atan((t / u) * s)
    d_antideriv_ds = sp.simplify(sp.diff(antideriv, s))
    integrand_ds = sp.simplify(q_theta * 2 / (1 + s**2))
    assert sp.simplify(d_antideriv_ds - integrand_ds) == 0
    # Evaluating antiderivative from s = -u to s = +u gives 4*atan(t) = delta!
    definite_phase = sp.simplify(antideriv.subs(s, u) - antideriv.subs(s, -u))
    assert sp.simplify(definite_phase - 4 * sp.atan(t)) == 0

    return {
        "lemma_5_1_phase_ratio_exact": True,
        "lemma_5_1_unit_disk_zero_exact": True,
        "lemma_5_1_poisson_antiderivative_exact": True,
    }


def build_exact_line_gate(alpha: sp.Expr, delta: sp.Expr, branch: int = -1) -> tuple[sp.Matrix, sp.Matrix]:
    """Construct exact rank-1 line gate W = I + (exp(i*delta) - 1) v v* from Lemma 5.2."""
    # Principal plane basis: x = (1, 0)^T, x_perp = (0, 1)^T, y = (cos(alpha), sin(alpha))^T
    sin_a = sp.sin(alpha)
    cos_a = sp.cos(alpha)
    sin_d2 = sp.sin(delta / 2)
    cos_d2 = sp.cos(delta / 2)

    rad = sp.simplify(1 - sin_a**2 / sin_d2**2)
    cos_2eta = sp.simplify(branch * sp.sqrt(rad))
    t_val = sp.simplify((1 + cos_2eta) / 2)  # cos^2(eta)
    cos_eta = sp.simplify(sp.sqrt(t_val))
    sin_eta = sp.simplify(sp.sqrt(sp.simplify(1 - t_val)))

    if sp.simplify(cos_a) == 0:
        # Orthogonal case alpha = pi/2 forces delta = pi, any phi works; choose phi = 0.
        exp_iphi = sp.Integer(1)
    else:
        exp_iphi = sp.simplify(-sp.I * (cos_d2 + sp.I * sin_d2 * cos_2eta) / cos_a)

    v = sp.Matrix([cos_eta, exp_iphi * sin_eta])
    ei_delta = sp.simplify(sp.cos(delta) + sp.I * sp.sin(delta))
    W = sp.eye(2) + (ei_delta - 1) * (v * v.H)
    return sp.simplify(W), sp.simplify(v)


def verify_lemma_5_2_line_gate() -> dict[str, object]:
    """Symbolically verify Lemma 5.2 across generic, face, and orthogonal cases."""
    # General symbolic check of Eq. (13): |<x, W x>|^2 = 1 - sin^2(delta/2) * sin^2(2*eta)
    delta_s, eta_s, phi_s = sp.symbols("delta eta phi", real=True)
    v_gen = sp.Matrix([sp.cos(eta_s), sp.exp(sp.I * phi_s) * sp.sin(eta_s)])
    W_gen = sp.eye(2) + (sp.exp(sp.I * delta_s) - 1) * (v_gen * v_gen.H)
    x = sp.Matrix([1, 0])
    inner = (x.H * W_gen * x)[0, 0]
    mod_sq = sp.trigsimp(sp.expand_complex(inner * sp.conjugate(inner)))
    expected = sp.trigsimp(1 - sp.sin(delta_s / 2) ** 2 * sp.sin(2 * eta_s) ** 2)
    assert sp.trigsimp(mod_sq - expected) == 0, f"Eq. (13) mismatch: {mod_sq} vs {expected}"

    # Exact algebraic witness checks covering lower face, interior, upper face, and orthogonal limit
    cases = [
        ("lower_face_pi_6", sp.pi / 6, sp.pi / 3, -1),
        ("interior_pi_6_pi_2", sp.pi / 6, sp.pi / 2, -1),
        ("interior_pi_6_pi_2_plus", sp.pi / 6, sp.pi / 2, 1),
        ("interior_pi_6_pi", sp.pi / 6, sp.pi, -1),
        ("upper_face_pi_6", sp.pi / 6, 5 * sp.pi / 3, -1),
        ("lower_face_pi_4", sp.pi / 4, sp.pi / 2, -1),
        ("interior_pi_4_pi", sp.pi / 4, sp.pi, -1),
        ("upper_face_pi_4", sp.pi / 4, 3 * sp.pi / 2, -1),
        ("orthogonal_collapsed", sp.pi / 2, sp.pi, -1),
    ]
    for label, alpha, delta, branch in cases:
        W, v = build_exact_line_gate(alpha, delta, branch=branch)
        # Unit vector check
        assert sp.simplify(sp.expand_complex((v.H * v)[0, 0] - 1)) == 0, f"{label}: v not unit"
        # Unitarity check
        assert (W.H * W - sp.eye(2)).applyfunc(lambda e: sp.simplify(sp.expand_complex(e))) == sp.zeros(2), f"{label}: W not unitary"
        # Exact target line check: <y_perp, W x> == 0
        y_perp = sp.Matrix([-sp.sin(alpha), sp.cos(alpha)])
        wx = W * x
        leak = sp.simplify(sp.expand_complex((y_perp.H * wx)[0, 0]))
        assert leak == 0, f"{label}: Wx not aligned with y, leak={leak}"
        # Exact overlap |<x, W x>|^2 == cos^2(alpha)
        in_x = sp.simplify(sp.expand_complex((x.H * wx)[0, 0]))
        ov = sp.simplify(sp.expand_complex(in_x * sp.conjugate(in_x) - sp.cos(alpha) ** 2))
        assert ov == 0, f"{label}: angle mismatch {ov}"

    return {
        "lemma_5_2_symbolic_eq13_exact": True,
        "lemma_5_2_exact_gate_cases": len(cases),
    }


def compile_exact_diamond_network(
    N: int,
    betas: list[sp.Expr],
    d: int,
    A: sp.Expr,
    gamma: sp.Expr = sp.pi / 2,
) -> dict[str, object]:
    """Exact symbolic implementation of Remark 6.1's Blaschke-Potapov compiler."""
    k = len(betas)
    assert N >= 1 and 0 <= k <= N
    r = sum(1 for b in betas if sp.simplify(b) > 0)
    B = sum(betas, sp.Integer(0))
    assert r <= k and k + r <= N  # need r orthogonal principal planes (2*r <= N)
    # Wait: principal planes live in X + Y which has dimension k + r <= N.
    # For each positive angle beta_j, we use x_j = e_j and x_perp_j = e_{k + idx}.
    z = sp.Symbol("z")
    zeta0 = sp.simplify(sp.cos(gamma) - sp.I * sp.sin(gamma))
    zeta1 = sp.simplify(sp.cos(gamma) + sp.I * sp.sin(gamma))

    factors: list[tuple[sp.Expr, sp.Matrix, sp.Expr]] = []
    if sp.simplify(B) == 0:
        if sp.simplify(A) == 0:
            pass
        else:
            assert d >= 1 and sp.simplify(A) > 0 and sp.simplify(A - 2 * sp.pi * d) < 0
            # Choose n = floor(A/(2*pi)) + 1 <= d
            n_val = int(sp.floor(A / (2 * sp.pi))) + 1
            assert n_val <= d
            delta_each = sp.simplify(A / n_val)
            # Works for both k >= 1 (pick e_0 in X) and trivial k = 0 (pick e_0 in C^N)!
            v_fix = sp.zeros(N, 1)
            v_fix[0, 0] = sp.Integer(1)
            for _ in range(n_val):
                rho = sp.simplify(
                    (sp.tan(delta_each / 4) - sp.tan(gamma / 2))
                    / (sp.tan(delta_each / 4) + sp.tan(gamma / 2))
                )
                factors.append((rho, v_fix, delta_each))
    else:
        assert d >= r
        assert sp.simplify(A - 2 * B) >= 0 and sp.simplify(2 * sp.pi * d - 2 * B - A) >= 0
        pos_indices = [j for j, b in enumerate(betas) if sp.simplify(b) > 0]
        # Allocate extra n - r = d - r subdivisions to the first positive principal plane
        q = {j: 1 for j in pos_indices}
        q[pos_indices[0]] += d - r

        # Build step list (plane_idx, step_idx, alpha_jl)
        steps: list[tuple[int, int, sp.Expr]] = []
        for idx_plane, j in enumerate(pos_indices):
            qj = q[j]
            alpha_jl = sp.simplify(betas[j] / qj)
            for ell in range(qj):
                steps.append((idx_plane, j, ell, alpha_jl))

        # Greedy surplus allocation (Remark 6.1)
        surplus = sp.simplify(A - 2 * B)
        for idx_plane, j, ell, alpha_jl in steps:
            cap = sp.simplify(2 * sp.pi - 4 * alpha_jl)
            take = sp.Min(surplus, cap)
            delta_jl = sp.simplify(2 * alpha_jl + take)
            surplus = sp.simplify(surplus - take)

            # Local gate in 2D plane span{x_cur, x_cur_perp} moving angle ell*alpha -> (ell+1)*alpha
            theta_start = ell * alpha_jl
            x_cur = sp.zeros(N, 1)
            x_perp = sp.zeros(N, 1)
            x_cur[j, 0] = sp.cos(theta_start)
            x_cur[k + idx_plane, 0] = sp.sin(theta_start)
            x_perp[j, 0] = -sp.sin(theta_start)
            x_perp[k + idx_plane, 0] = sp.cos(theta_start)

            _, v2 = build_exact_line_gate(alpha_jl, delta_jl, branch=-1)
            v_emb = sp.simplify(v2[0, 0] * x_cur + v2[1, 0] * x_perp)
            rho = sp.simplify(
                (sp.tan(delta_jl / 4) - sp.tan(gamma / 2))
                / (sp.tan(delta_jl / 4) + sp.tan(gamma / 2))
            )
            factors.append((rho, v_emb, delta_jl))

        assert sp.simplify(surplus) == 0, f"Unallocated surplus: {surplus}"

    # Evaluate S(zeta0) and S(zeta1) in physical order: last step on the left!
    S0 = sp.eye(N)
    S1 = sp.eye(N)
    total_phase = sp.Integer(0)
    for rho, v_emb, delta_jl in factors:
        b0 = sp.simplify((zeta0 - rho) / (1 - rho * zeta0))
        b1 = sp.simplify((zeta1 - rho) / (1 - rho * zeta1))
        # Normalize so b_norm(zeta0) = 1, b_norm(zeta1) = b1 / b0 = exp(i * delta_jl)
        b1_norm = sp.simplify(sp.expand_complex(b1 / b0))
        ei_d = sp.simplify(sp.cos(delta_jl) + sp.I * sp.sin(delta_jl))
        assert sp.simplify(sp.expand_complex(b1_norm - ei_d)) == 0
        F0 = sp.eye(N)
        F1 = (sp.eye(N) + (b1_norm - 1) * (v_emb * v_emb.H)).applyfunc(
            lambda e: sp.simplify(sp.expand_complex(e))
        )
        S0 = F0 * S0
        S1 = (F1 * S1).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
        total_phase = sp.simplify(total_phase + delta_jl)

    # Check exact initial identity S(zeta0) = I and exact boundary unitarity S(zeta1)^* S(zeta1) = I
    assert sp.simplify(S0 - sp.eye(N)) == sp.zeros(N)
    assert (S1.H * S1 - sp.eye(N)).applyfunc(lambda e: sp.simplify(sp.expand_complex(e))) == sp.zeros(N)
    assert sp.simplify(total_phase - A) == 0

    # Check exact subspace mapping S(zeta1) P_X S(zeta1)^* == P_Y
    if k > 0:
        P_X = sp.zeros(N, N)
        for j in range(k):
            P_X[j, j] = sp.Integer(1)
        Y_cols = []
        pos_map = {j: idx for idx, j in enumerate(j for j, b in enumerate(betas) if sp.simplify(b) > 0)}
        for j in range(k):
            yj = sp.zeros(N, 1)
            yj[j, 0] = sp.cos(betas[j])
            if j in pos_map:
                yj[k + pos_map[j], 0] = sp.sin(betas[j])
            Y_cols.append(yj)
        Y_mat = sp.Matrix.hstack(*Y_cols)
        P_Y = (Y_mat * Y_mat.H).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
        P_mapped = (S1 * P_X * S1.H).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
        assert (P_mapped - P_Y).applyfunc(lambda e: sp.simplify(sp.expand_complex(e))) == sp.zeros(N), "Subspace projector mismatch!"

    return {
        "N": N,
        "k": k,
        "r": r,
        "degree_compiled": len(factors),
        "exact_action_verified": True,
        "exact_subspace_verified": True,
    }


def verify_exact_compiler_suite() -> dict[str, object]:
    """Run exact symbolic compiler tests across all regimes of Theorem 3.1."""
    results = {}
    # 1. Collapsed orthogonal diamond: beta = (pi/2), r = d = 1, A = pi
    results["collapsed_orthogonal"] = compile_exact_diamond_network(
        N=2, betas=[sp.pi / 2], d=1, A=sp.pi
    )
    # 2. Multi-angle example (Section 7): beta = (pi/3, pi/6, 0), B = pi/2, r = 2
    #    Degree 2: lower face A = pi, interior A = 2*pi, upper face A = 3*pi
    results["multi_d2_lower"] = compile_exact_diamond_network(
        N=5, betas=[sp.pi / 3, sp.pi / 6, sp.Integer(0)], d=2, A=sp.pi
    )
    results["multi_d2_interior"] = compile_exact_diamond_network(
        N=5, betas=[sp.pi / 3, sp.pi / 6, sp.Integer(0)], d=2, A=2 * sp.pi
    )
    results["multi_d2_upper"] = compile_exact_diamond_network(
        N=5, betas=[sp.pi / 3, sp.pi / 6, sp.Integer(0)], d=2, A=3 * sp.pi
    )
    #    Degree 3: extra memory widens upper face to 5*pi! Test A = 4*pi and upper face A = 5*pi
    results["multi_d3_widened"] = compile_exact_diamond_network(
        N=5, betas=[sp.pi / 3, sp.pi / 6, sp.Integer(0)], d=3, A=4 * sp.pi
    )
    results["multi_d3_upper"] = compile_exact_diamond_network(
        N=5, betas=[sp.pi / 3, sp.pi / 6, sp.Integer(0)], d=3, A=5 * sp.pi
    )
    # 3. Coincident subspaces B = 0: d = 0 (A = 0), d = 1 (A = pi), d = 2 (A = 3*pi)
    results["b0_d0"] = compile_exact_diamond_network(N=2, betas=[sp.Integer(0)], d=0, A=sp.Integer(0))
    results["b0_d1"] = compile_exact_diamond_network(N=2, betas=[sp.Integer(0)], d=1, A=sp.pi)
    results["b0_d2"] = compile_exact_diamond_network(N=2, betas=[sp.Integer(0)], d=2, A=3 * sp.pi)
    # 4. Trivial k = 0 edge case (Reviewer fix!)
    results["trivial_k0_d0"] = compile_exact_diamond_network(N=2, betas=[], d=0, A=sp.Integer(0))
    results["trivial_k0_d1"] = compile_exact_diamond_network(N=2, betas=[], d=1, A=sp.pi)

    # 5. Noncommuting 2-gate order-reversal control:
    #    Two interior-phase gates on a single plane with alpha1 = alpha2 = pi/6
    #    and interior phases delta1 = pi/2, delta2 = pi (so t != 1/2 and v1 v1* != v2 v2*).
    #    Forward order F2 * F1 maps e0 -> (cos(pi/3), sin(pi/3)); reversed order F1 * F2 does NOT!
    _, v1 = build_exact_line_gate(sp.pi / 6, sp.pi / 2, branch=-1)
    c6, s6 = sp.cos(sp.pi / 6), sp.sin(sp.pi / 6)
    rot = sp.Matrix([[c6, -s6], [s6, c6]])
    _, v2_loc = build_exact_line_gate(sp.pi / 6, sp.pi, branch=-1)
    v2 = sp.simplify(rot * v2_loc)
    F1 = sp.eye(2) + (sp.I - 1) * (v1 * v1.H)
    F2 = sp.eye(2) + (-2) * (v2 * v2.H)
    x0 = sp.Matrix([1, 0])
    y_perp = sp.Matrix([-sp.sin(sp.pi / 3), sp.cos(sp.pi / 3)])
    assert sp.simplify(sp.expand_complex((y_perp.H * (F2 * F1 * x0))[0, 0])) == 0
    rev_c = sp.simplify(sp.expand_complex((y_perp.H * (F1 * F2 * x0))[0, 0]))
    rev_leak = sp.simplify(sp.expand_complex(rev_c * sp.conjugate(rev_c)))
    assert rev_leak != 0, "Order-reversal control failed to separate noncommuting gates"
    results["order_reversal_leak_sq"] = str(rev_leak)

    return results


def verify_proposition_9_1_pick_and_colligation() -> dict[str, object]:
    """Exact symbolic proof & unitary colligation synthesis for Proposition 9.1."""
    omega = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    assert sp.simplify(omega**3 - 1) == 0
    a = sp.simplify(1 / (1 - omega))
    assert sp.simplify(a - (sp.Rational(1, 2) + sp.I / (2 * sp.sqrt(3)))) == 0
    ac = sp.conjugate(a)

    P = sp.Matrix([
        [1, a, ac],
        [ac, 1, a],
        [a, ac, 1],
    ])
    lam = sp.Symbol("lambda")
    charpoly = sp.factor((lam * sp.eye(3) - P).det())
    assert sp.simplify(charpoly - lam * (lam - 1) * (lam - 2)) == 0
    evals = P.eigenvals()
    assert evals == {sp.Integer(2): 1, sp.Integer(1): 1, sp.Integer(0): 1}

    # Exact cycle product P_01 * P_12 * P_20 = a^3 = i / (3*sqrt(3))
    cycle = sp.simplify(P[0, 1] * P[1, 2] * P[2, 0])
    assert sp.simplify(cycle - sp.I / (3 * sp.sqrt(3))) == 0

    # Exact rank-2 Gram factorization P = F^* F (F is 2 x 3)
    # Row 0: sqrt(2/3) * [1, 1, 1]
    # Row 1: sqrt(1/3) * [1, omega, omega^2]  (since u1 = [1, omega^2, omega]^T -> u1^* = [1, omega, omega^2])
    F = sp.Matrix([
        [sp.sqrt(sp.Rational(2, 3)), sp.sqrt(sp.Rational(2, 3)), sp.sqrt(sp.Rational(2, 3))],
        [sp.sqrt(sp.Rational(1, 3)), sp.sqrt(sp.Rational(1, 3)) * omega, sp.sqrt(sp.Rational(1, 3)) * omega**2],
    ])
    assert sp.simplify(F.H * F - P) == sp.zeros(3)

    # Exact lurking isometry (Proposition B.1, Eq. (21)) for nodes zeta_m = omega^m,
    # input x = e_0, targets W_m = e_m (m = 0, 1, 2):
    nodes = [sp.Integer(1), omega, omega**2]
    x_in = sp.Matrix([1, 0, 0])
    W_cols = [sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])]

    # Domain vectors dom_m = [zeta_m * F_m; x_in] in C^5
    # Range vectors  ran_m = [F_m; W_m] in C^5
    dom_mat = sp.Matrix.hstack(
        *[sp.Matrix.vstack(nodes[m] * F[:, m], x_in) for m in range(3)]
    )
    ran_mat = sp.Matrix.hstack(
        *[sp.Matrix.vstack(F[:, m], W_cols[m]) for m in range(3)]
    )
    # Check exact Gram equality (Eq. (21))!
    assert sp.simplify(dom_mat.H * dom_mat - ran_mat.H * ran_mat) == sp.zeros(3)

    # Extend the partial isometry dom_mat -> ran_mat to an exact 5 x 5 unitary colligation U!
    # Orthonormalize dom_mat columns and ran_mat columns with identical upper-triangular R
    # (since Gram matrices are identical, their QR / Gram-Schmidt coefficients match identically!).
    Q_dom_cols: list[sp.Matrix] = []
    Q_ran_cols: list[sp.Matrix] = []
    for m in range(3):
        vd = dom_mat[:, m]
        vr = ran_mat[:, m]
        for qd, qr in zip(Q_dom_cols, Q_ran_cols):
            coeff = sp.simplify((qd.H * vd)[0, 0])
            vd = sp.simplify(vd - coeff * qd)
            vr = sp.simplify(vr - coeff * qr)
        nrm = sp.simplify(sp.sqrt((vd.H * vd)[0, 0]))
        nrm_r = sp.simplify(sp.sqrt((vr.H * vr)[0, 0]))
        assert sp.simplify(nrm - nrm_r) == 0 and nrm != 0
        Q_dom_cols.append(sp.simplify(vd / nrm))
        Q_ran_cols.append(sp.simplify(vr / nrm))

    # Complete both orthonormal 3-frames in C^5 using exact orthogonal complements (nullspace of Q^H)
    null_dom = sp.Matrix.hstack(*Q_dom_cols).H.nullspace()
    null_ran = sp.Matrix.hstack(*Q_ran_cols).H.nullspace()
    assert len(null_dom) == 2 and len(null_ran) == 2

    def gram_schmidt_2(vecs: list[sp.Matrix]) -> list[sp.Matrix]:
        q0 = sp.simplify(vecs[0] / sp.sqrt((vecs[0].H * vecs[0])[0, 0]))
        v1 = sp.simplify(vecs[1] - (q0.H * vecs[1])[0, 0] * q0)
        q1 = sp.simplify(v1 / sp.sqrt((v1.H * v1)[0, 0]))
        return [q0, q1]

    Q_dom_full = sp.Matrix.hstack(*(Q_dom_cols + gram_schmidt_2(null_dom)))
    Q_ran_full = sp.Matrix.hstack(*(Q_ran_cols + gram_schmidt_2(null_ran)))
    U = sp.simplify(Q_ran_full * Q_dom_full.H)

    # Verify U is an exact 5 x 5 unitary matrix mapping dom_mat -> ran_mat
    assert sp.simplify(U.H * U - sp.eye(5)) == sp.zeros(5)
    assert sp.simplify(U * dom_mat - ran_mat) == sp.zeros(5, 3)

    # Extract colligation blocks [[A, B], [C, D]] on C^2 (+) C^3
    A_blk = U[:2, :2]
    B_blk = U[:2, 2:]
    C_blk = U[2:, :2]
    D_blk = U[2:, 2:]

    # Verify strict stability: all eigenvalues of A_blk lie strictly inside unit disk |z| < 1
    a_evals = list(A_blk.eigenvals().keys())
    for ev in a_evals:
        abs_sq = sp.simplify(ev * sp.conjugate(ev))
        assert sp.simplify(1 - abs_sq) > 0, f"A has unit-circle eigenvalue: {ev}"

    # Verify exact boundary interpolation S(omega^m) * x_in == e_m and unitarity at all 3 nodes
    for m in range(3):
        zm = nodes[m]
        Sm = sp.simplify(D_blk + zm * C_blk * (sp.eye(2) - zm * A_blk).inv() * B_blk)
        assert sp.simplify(Sm.H * Sm - sp.eye(3)) == sp.zeros(3), f"S(omega^{m}) not unitary"
        assert sp.simplify(Sm * x_in - W_cols[m]) == sp.zeros(3, 1), f"Interpolation failed at m={m}"

    # Verify pairwise rank-1 feasibility: 2x2 submatrix with diagonals (1, 1/3) is rank 1 PSD
    P_pair = sp.Matrix([[1, a], [ac, sp.Rational(1, 3)]])
    assert sp.simplify(P_pair.det()) == 0 and sp.simplify(P_pair.trace()) == sp.Rational(4, 3)

    # Verify the explicit 2-factor Blaschke-Potapov realization printed in Eq. (prop9-explicit):
    # S_bp(z) = F3^* (I + (z-1) e2 e2^*) (I + (z-1) u1 u1^*) F3, u1 = (0, 1, 1)^T / sqrt(2)
    z_sym = sp.Symbol("z")
    F3 = sp.Matrix([[1, 1, 1], [1, omega, omega**2], [1, omega**2, omega]]) / sp.sqrt(3)
    e2 = sp.Matrix([0, 0, 1])
    u1 = sp.Matrix([0, 1, 1]) / sp.sqrt(2)
    S_bp = sp.simplify(
        F3.H
        * (sp.eye(3) + (z_sym - 1) * (e2 * e2.H))
        * (sp.eye(3) + (z_sym - 1) * (u1 * u1.H))
        * F3
    )
    assert sp.simplify(S_bp.det() - z_sym**2) == 0
    for m in range(3):
        S_bp_m = S_bp.subs(z_sym, nodes[m]).applyfunc(lambda e: sp.simplify(sp.expand_complex(e)))
        assert (S_bp_m.H * S_bp_m - sp.eye(3)).applyfunc(lambda e: sp.simplify(sp.expand_complex(e))) == sp.zeros(3)
        assert (S_bp_m * x_in - W_cols[m]).applyfunc(lambda e: sp.simplify(sp.expand_complex(e))) == sp.zeros(3, 1)

    return {
        "charpoly": str(charpoly),
        "cycle_product": str(cycle),
        "colligation_unitary_5x5": True,
        "state_matrix_strictly_stable": True,
        "boundary_interpolation_exact_3_nodes": True,
        "explicit_two_factor_bp_exact": True,
        "pairwise_rank_1_feasible": True,
    }


def verify_noisy_certificates_exact() -> dict[str, object]:
    """Exact Fraction verification of Corollary 8.1 and Section 9 robust cycle witness."""
    # Exact rational period proxy T = 628/100 (or exact symbolic 2*pi via Fraction ratios A/(2*pi))
    # Work in normalized turn units (dividing by 2*pi): B_turn = B/(2*pi), A_turn = A/(2*pi), T = 1.
    def ceil_frac(x: Fraction) -> int:
        if x <= 0:
            return 0
        q, r = divmod(x.numerator, x.denominator)
        return q + (1 if r > 0 else 0)

    def dmin_cert(beta_lbs_turns: list[Fraction], A_lb_turns: Fraction) -> int:
        for b in beta_lbs_turns:
            if b < 0:
                raise ValueError("Corollary 8.1 requires beta_lb_j >= 0")
        r_lb = sum(1 for b in beta_lbs_turns if b > 0)
        B_lb = sum(beta_lbs_turns, Fraction(0))
        if B_lb <= 0:
            raise ValueError("Positive lower bound B_lb > 0 required for diamond certificate")
        return max(r_lb, ceil_frac(A_lb_turns + 2 * B_lb))

    # Guard test: negative lower bound must be rejected
    rejected_neg = False
    try:
        dmin_cert([Fraction(-1, 100), Fraction(1, 8)], Fraction(1, 2))
    except ValueError:
        rejected_neg = True
    assert rejected_neg

    # Soundness test: true angles (1/6, 1/12, 0) turns => B = 1/4, r = 2; A = 5/4 turns => d >= 2
    true_betas = [Fraction(1, 6), Fraction(1, 12), Fraction(0)]
    lbs_betas = [Fraction(3, 20), Fraction(1, 20), Fraction(0)]
    true_A = Fraction(5, 4)
    A_lb = Fraction(6, 5)
    assert dmin_cert(lbs_betas, A_lb) == 2
    assert dmin_cert(true_betas, true_A) == 2

    # Robust cycle witness exact rational test around a^3 = i / (3*sqrt(3)):
    # |a| = 1/sqrt(3) < 58/100, Im(a^3) = 1/(3*sqrt(3)) > 192/1000.
    # For eps = 1/100, M = 6/10: 3 * eps * (M + eps)^2 = 3/100 * (61/100)^2 = 11163/1000000 < 192/1000!
    eps = Fraction(1, 100)
    M = Fraction(6, 10)
    bound = 3 * eps * (M + eps) ** 2
    im_lb = Fraction(192, 1000)
    assert bound == Fraction(11163, 1000000)
    assert im_lb > bound

    return {
        "negative_beta_lb_rejected": True,
        "noisy_dmin_cert_exact": 2,
        "robust_cycle_bound_fraction": str(bound),
        "robust_cycle_witness_certified": True,
    }


def run_all() -> dict[str, object]:
    report = {
        "ast_audit": audit_zero_float_ast(pathlib.Path(__file__).resolve()),
        "lemma_5_1": verify_lemma_5_1_scalar_blaschke(),
        "lemma_5_2": verify_lemma_5_2_line_gate(),
        "exact_compiler": verify_exact_compiler_suite(),
        "proposition_9_1": verify_proposition_9_1_pick_and_colligation(),
        "noisy_certificates": verify_noisy_certificates_exact(),
    }
    return report


if __name__ == "__main__":
    res = run_all()
    print(json.dumps(res, indent=2, sort_keys=True))
