"""
Pytest verification suite (`pytest -W error`) for:
  "The Action-Memory Diamond: Exact Resource Regions for Passive Matrix Networks"
  (ARR-2026-1CYF5ZA33T9A2AD6, v2)
"""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src" / "python"))

import verify_action_memory_diamond_v2 as exact_v
import generate_figures_and_numerical_audit as num_v


def test_zero_float_ast_audit() -> None:
    res = exact_v.audit_zero_float_ast(pathlib.Path(exact_v.__file__).resolve())
    assert res["passed"] is True
    assert res["float_literals"] == 0
    assert res["float_calls"] == 0
    assert res["forbidden_imports"] == 0


def test_lemma_5_1_exact_symbolic() -> None:
    res = exact_v.verify_lemma_5_1_scalar_blaschke()
    assert res["lemma_5_1_phase_ratio_exact"] is True
    assert res["lemma_5_1_unit_disk_zero_exact"] is True
    assert res["lemma_5_1_poisson_antiderivative_exact"] is True


def test_lemma_5_2_exact_symbolic() -> None:
    res = exact_v.verify_lemma_5_2_line_gate()
    assert res["lemma_5_2_symbolic_eq13_exact"] is True
    assert res["lemma_5_2_exact_gate_cases"] == 9


def test_exact_compiler_all_regimes() -> None:
    res = exact_v.verify_exact_compiler_suite()
    for key in (
        "collapsed_orthogonal",
        "multi_d2_lower",
        "multi_d2_interior",
        "multi_d2_upper",
        "multi_d3_widened",
        "multi_d3_upper",
        "b0_d0",
        "b0_d1",
        "b0_d2",
        "trivial_k0_d0",
        "trivial_k0_d1",
    ):
        assert res[key]["exact_action_verified"] is True
        assert res[key]["exact_subspace_verified"] is True
    assert res["order_reversal_leak_sq"] != "0"


def test_proposition_9_1_exact_pick_and_colligation() -> None:
    res = exact_v.verify_proposition_9_1_pick_and_colligation()
    assert res["colligation_unitary_5x5"] is True
    assert res["state_matrix_strictly_stable"] is True
    assert res["boundary_interpolation_exact_3_nodes"] is True
    assert res["pairwise_rank_1_feasible"] is True


def test_noisy_certificates_exact() -> None:
    res = exact_v.verify_noisy_certificates_exact()
    assert res["negative_beta_lb_rejected"] is True
    assert res["noisy_dmin_cert_exact"] == 2
    assert res["robust_cycle_witness_certified"] is True


def test_numerical_campaign_frozen_tolerances() -> None:
    camp = num_v.run_numerical_campaign(seed=20261205)
    s = camp["summary"]
    assert s["scalar_phase_512_max_err"] < 2e-9
    assert s["gate_2048_max_leak_err"] < 5e-8
    assert s["gate_2048_max_norm_err"] < 5e-8
    assert s["random_128_max_unitarity_err"] < 2e-8
    assert s["random_128_min_Q_eig"] > -2e-8
    assert s["random_128_max_arc_err"] < 2e-7
    assert s["random_128_max_angle_err"] < 2e-7
    assert s["random_128_max_full_circle_err"] < 5e-7
    assert s["flagship"]["angle_err"] < 1e-14
    assert s["flagship"]["arc_action_err"] < 1e-11
    assert s["flagship"]["full_circle_err"] < 1e-11
    assert s["noisy_cycle_1024_certified"] == 1024
    assert s["null_control_1024_false_positives"] == 0
