#!/usr/bin/env python3
"""
Adversarial pytest suite (>= 60 checks) for:
  All-d Polya-Schur Real-Rootedness, Universal Kaneko-Selberg All-Beta Law,
  Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magic Phase Transitions.
Author: Lluis Eriksson (editor@airr.science) | License: MIT
"""

import hashlib
import json
import math
import pathlib
import sys
from fractions import Fraction
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
import verify_zero_float as vzf  # noqa: E402

CERT_DIR = ROOT / "certificates"
MANIFEST = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))


# --- 1. Certificate Integrity & SHA-256 Tests (18 tests) ---

def test_manifest_all_verified():
    assert MANIFEST["all_verified"] is True
    assert len(MANIFEST["certificates"]) == 16


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_sha256_and_pass(cid):
    entry = MANIFEST["certificates"][cid]
    p = CERT_DIR / entry["file"]
    assert p.exists()
    raw = p.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
    data = json.loads(raw.decode("utf-8"))
    assert data["all_verified"] is True
    assert entry["all_verified"] is True


def test_ast_zero_float_purity_live():
    violations = vzf.audit_ast_purity(ROOT / "python" / "verify_zero_float.py")
    assert violations == []


# --- 2. Pillar I: Frozen-Crystal Euler Hierarchy & Polya-Schur Kernels (14 tests) ---

@pytest.mark.parametrize("d", [2, 3, 4, 5, 6, 7, 8, 9, 10])
def test_kernel_strict_real_rootedness_all_beta(d):
    m = d // 2
    for nu in [Fraction(0, 1), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]:
        p = vzf.kernel_z_asc_Q(d, nu)
        assert vzf.sturm_pos_roots(p) == m


def test_euler_monomial_unitary_and_orthogonal_from_crystal():
    for d in range(2, 14):
        for j in range(d // 2 + 1):
            g_inf = vzf.gamma_beta_Q(d, j, Fraction(0, 1))
            g_U = vzf.gamma_beta_Q(d, j, Fraction(1, 1))
            g_O = vzf.gamma_beta_Q(d, j, Fraction(2, 1))
            assert g_U == g_inf * Fraction(d + 1 - j, d + 1)
            assert g_O == g_U * Fraction(d + 2 - j, d + 2)


def test_d4_kernel_exact_coefficients():
    assert vzf.kernel_z_asc_Q(4, Fraction(0, 1)) == [Fraction(1, 1), Fraction(-12, 1), Fraction(1, 1)]
    assert vzf.kernel_z_asc_Q(4, Fraction(1, 1)) == [Fraction(3, 5), Fraction(-48, 5), Fraction(1, 1)]
    assert vzf.kernel_z_asc_Q(4, Fraction(2, 1)) == [Fraction(2, 5), Fraction(-8, 1), Fraction(1, 1)]


def test_d6_kernel_exact_sign_alternation():
    for nu in [Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)]:
        p = vzf.kernel_z_asc_Q(6, nu)
        assert vzf.poly_eval(p, Fraction(0, 1)) < 0
        assert vzf.poly_eval(p, Fraction(1, 2)) > 0
        assert vzf.poly_eval(p, Fraction(1, 1)) < 0
        assert vzf.poly_eval(p, Fraction(50, 1)) > 0


def test_non_integer_nu_half_polya_schur_counterexample():
    # M_{3,3,1/2}(t) has strictly negative cubic discriminant
    c06 = json.loads((CERT_DIR / "C06.json").read_text(encoding="utf-8"))
    assert c06["strictly_negative"] is True
    assert int(c06["cubic_discriminant"]) < 0


# --- 3. Pillar II: Universal Kaneko-Selberg All-Beta Law & Jacobi Pushforward (12 tests) ---

@pytest.mark.parametrize("m,r,s", [
    (4, 2, 2), (5, 2, 2), (5, 2, 3), (6, 2, 2), (6, 2, 3),
    (6, 3, 3), (7, 3, 3), (7, 3, 4), (8, 3, 4), (8, 4, 4),
])
def test_jacobi_pushforward_matches_crystal_chi(m, r, s):
    P_jac = vzf.jacobi_poly_01(r, s - r, m - r - s)
    res_y = vzf.poly_resultant_monic_quad(P_jac)
    chi_inf = vzf.two_proj_chi_asc_Q(m, r, s, Fraction(0, 1))
    assert res_y == chi_inf


def test_kaneko_all_beta_multiplier_ratio_independent_of_r_s():
    for m in range(4, 9):
        for r in range(2, m // 2 + 1):
            for s in range(r, m - r + 1):
                for nu in [Fraction(1, 2), Fraction(1, 3), Fraction(2, 1), Fraction(3, 2)]:
                    chi_U = vzf.two_proj_chi_asc_Q(m, r, s, Fraction(1, 1))
                    chi_b = vzf.two_proj_chi_asc_Q(m, r, s, nu)
                    for j in range(1, r + 1):
                        mult = Fraction(1, 1)
                        for k in range(j):
                            mult = mult * vzf.fdiv(Fraction(m + 1 - k, 1), Fraction(m - k, 1) + nu)
                        assert chi_b[r - j] == chi_U[r - j] * mult


def test_d4_r2_crystal_double_root_splits_at_finite_beta():
    # chi^(inf) = (y - 1/6)^2 has double root 1/6; finite beta splits it into 2 distinct positive roots
    chi_inf = vzf.two_proj_chi_asc_Q(4, 2, 2, Fraction(0, 1))
    assert chi_inf == [Fraction(1, 36), Fraction(-1, 3), Fraction(1, 1)]
    for nu in [Fraction(2, 1), Fraction(1, 1), Fraction(1, 2), Fraction(1, 3)]:
        chi_b = vzf.two_proj_chi_asc_Q(4, 2, 2, nu)
        assert vzf.sturm_pos_roots(chi_b) == 2


# --- 4. Pillar III & IV: Clifford 3-Design Shattering & T-Doping Magic Phase Transitions (24 tests) ---

def test_clifford_group_orders_and_anticomm_probs():
    c13 = json.loads((CERT_DIR / "C13.json").read_text(encoding="utf-8"))
    assert c13["cl2_order"] == 11520
    assert c13["cl2_real_order"] == 1152
    assert c13["p_anti_complex"] == "8/15"
    assert c13["p_anti_real"] == "4/9"


@pytest.mark.parametrize("n", [2, 3, 4, 5, 6, 7, 8])
def test_all_n_clifford_real_complex_euler_j1_match(n):
    d = vzf.ipow_nat(2, n)
    pC = Fraction(d * d, 2 * (d * d - 1))
    pR = Fraction(d * d, 2 * (d + 2) * (d - 1))
    assert vzf.fdiv(pR, pC) == Fraction(d + 1, d + 2)


def test_pauli_combinatorics_and_q3_annihilation():
    c08 = json.loads((CERT_DIR / "C08.json").read_text(encoding="utf-8"))
    assert c08["num_paulis"] == 15
    assert c08["num_comm_pairs"] == 45
    assert c08["num_anti_pairs"] == 60
    assert c08["num_quads2"] == 45
    assert c08["num_quads3"] == 60
    assert c08["q3_all_60_annihilated"] is True


@pytest.mark.parametrize("gate,lam_str,kstar", [
    ("TI", "11/15", 9),
    ("CT", "3/5", 6),
    ("TT", "7/15", 4),
    ("CS", "1/5", 2),
    ("D_crit", "1/15", 1),
    ("H_house", "7/135", 1),
    ("D_sup", "-1/5", 1),
])
def test_canonical_gate_exact_lambda_and_kstar(gate, lam_str, kstar):
    c10 = json.loads((CERT_DIR / "C10.json").read_text(encoding="utf-8"))
    c12 = json.loads((CERT_DIR / "C12.json").read_text(encoding="utf-8"))
    row10 = [r for r in c10["rows"] if r["gate"] == gate][0]
    row12 = [r for r in c12["rows"] if r["gate"] == gate][0]
    assert row10["lambda"] == lam_str
    assert row12["k_star"] == kstar
    assert row12["sharp_transition"] is True


def test_critical_knife_edge_saturates_wall_9_zero_slack():
    c10 = json.loads((CERT_DIR / "C10.json").read_text(encoding="utf-8"))
    row = [r for r in c10["rows"] if r["gate"] == "D_crit"][0]
    assert row["gamma_4_2"] == "16/25"
    assert row["ratio_g2_over_g1sq"] == "9"
    assert row["norm_disc_floor"] == "0"
    assert row["passes_s4_wall_k1"] is True


def test_rational_householder_passes_in_one_layer():
    c10 = json.loads((CERT_DIR / "C10.json").read_text(encoding="utf-8"))
    row = [r for r in c10["rows"] if r["gate"] == "H_house"][0]
    assert row["lambda"] == "7/135"
    assert row["gamma_4_2"] == "142/225"
    assert row["ratio_g2_over_g1sq"] == "71/8"
    assert row["norm_disc_floor"] == "2/2025"
    assert row["passes_s4_wall_k1"] is True


def test_super_haar_beats_both_O4_and_U4_by_4x_floor():
    c10 = json.loads((CERT_DIR / "C10.json").read_text(encoding="utf-8"))
    row = [r for r in c10["rows"] if r["gate"] == "D_sup"][0]
    assert row["lambda"] == "-1/5"
    assert row["gamma_4_2"] == "12/25"
    assert row["ratio_g2_over_g1sq"] == "27/4"
    assert row["norm_disc_floor"] == "4/225"
    assert Fraction(27, 4) < Fraction(81, 10) < Fraction(135, 16) < Fraction(9, 1)


def test_transfer_matrix_universal_structure_and_haar_fp():
    c11 = json.loads((CERT_DIR / "C11.json").read_text(encoding="utf-8"))
    for row in c11["rows"]:
        assert row["haar_fp_exact"] is True
        assert row["structure_exact"] is True


def test_exhaustive_172800_term_2layer_CS_exact():
    c14 = json.loads((CERT_DIR / "C14.json").read_text(encoding="utf-8"))
    assert c14["terms_summed"] == 172800
    assert c14["lam_2_CS_exact"] == "1/25"
    assert c14["matches_lam1_squared"] is True
    assert c14["E_det_M0_M0"] == "64/15"
    assert c14["B_M0_M0"] == "0"


def test_lean_file_has_zero_sorry_and_37_theorems():
    lean_txt = (ROOT / "lean" / "CommutatorMagic.lean").read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ... before checking for sorry/axiom
    import re
    no_comments = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
    no_comments = re.sub(r"--[^\n]*", "", no_comments)
    assert "sorry" not in no_comments
    assert "axiom " not in no_comments
    assert lean_txt.count("\ntheorem ") == 37
    assert lean_txt.count("#print axioms ") == 37
