#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures (PDF + PNG) for:
  All-d Polya-Schur Real-Rootedness, Universal Kaneko-Selberg All-Beta Law,
  Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magic Phase Transitions.
Author: Lluis Eriksson (editor@airr.science) | License: CC-BY-4.0 / MIT
"""

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)


def gamma_beta(d, j, nu):
    g_inf = math.factorial(j) * math.factorial(d - 2 * j) / math.factorial(d - j)
    if nu == 0.0:
        return g_inf
    mult = 1.0
    for k in range(j):
        mult *= (d - k) / (d + nu - k)
    return g_inf * mult


def kernel_roots_x(d, nu):
    m = d // 2
    coeffs = [((-1) ** j) * (math.comb(d, 2 * j) ** 2) * gamma_beta(d, j, nu) for j in range(m + 1)]
    yr = np.sort(np.real(np.roots(coeffs)))
    return np.sqrt(np.maximum(yr, 0.0))


def two_proj_roots_x(m, r, s, nu):
    coeffs = []
    for j in range(r + 1):
        num = 1.0
        den = float(math.factorial(j))
        for k in range(j):
            num *= (r - k) * (s - k) * (m - r - k) * (m - s - k)
            den *= (m - 2 * k) * (m - 2 * k - 1) * (m + nu - k)
        coeffs.append(((-1) ** j) * num / den)
    yr = np.sort(np.real(np.roots(coeffs)))
    return np.sqrt(np.maximum(yr, 0.0))


# ============================================================================
# Figure 1: All-d Frozen-Crystal -> Unitary -> Orthogonal Root Interlacing
#           & Continuous-beta Two-Projection Splitting (m = 10, r = s = 5)
# ============================================================================
def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): Positive roots of z_8^(beta)(x) across nu = 2/beta in [0, 3]
    nus = np.linspace(0.0, 3.0, 240)
    d = 8
    tracks = np.array([kernel_roots_x(d, nu) for nu in nus])
    colors = ["#1f4e79", "#2e8b57", "#d95f02", "#7570b3"]
    for idx in range(d // 2):
        ax1.plot(nus, tracks[:, idx], color=colors[idx], lw=2.0, label=rf"Root $r_{idx+1}(\nu)$")
    for nu_mark, lbl, col in [(0.0, r"$\beta=\infty$", "#111111"),
                              (0.5, r"$\mathrm{Sp}(8)_{\mathrm{red}}$", "#984ea3"),
                              (1.0, r"$U(8)$", "#1f78b4"),
                              (2.0, r"$O(8)$", "#e31a1c")]:
        ax1.axvline(nu_mark, color=col, ls="--", lw=1.0, alpha=0.75)
        ax1.text(nu_mark + 0.05, 7.6, lbl, color=col, fontsize=8.4, rotation=90, va="top")
    ax1.set_title(r"(a) Monotone Root Contraction of $z_8^{(\beta)}(x)$ ($\nu = 2/\beta$)")
    ax1.set_xlabel(r"Inverse Dyson index $\nu = 2/\beta$")
    ax1.set_ylabel(r"Positive roots $r_k(\nu)$ of $z_8^{(\beta)}(x)$")
    ax1.set_xlim(-0.08, 3.05)
    ax1.set_ylim(0.0, 11.4)
    ax1.grid(True, alpha=0.28)
    ax1.legend(loc="center right", framealpha=0.92)

    # Panel (b): Two-projection chi_{10,5,5}^{(beta)}(x) roots vs Jacobi crystal limit (nu=0)
    m, r, s = 10, 5, 5
    nus_b = np.linspace(0.0, 2.5, 250)
    tracks_b = np.array([two_proj_roots_x(m, r, s, nu) for nu in nus_b])
    # Exact double roots at nu=0: x_1=x_2=0.211446, x_3=x_4=0.421323 (preserved at nu=1 by Thm 3.1(c)!)
    x2_exact = tracks_b[0, 1]
    x4_exact = tracks_b[0, 3]
    x4_half = two_proj_roots_x(m, r, s, 0.5)[3]
    ax2.axhline(x4_exact, color="#555555", ls=":", lw=0.9, alpha=0.75, zorder=1)
    ax2.axhline(x2_exact, color="#555555", ls=":", lw=0.9, alpha=0.75, zorder=1)
    c5 = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a", "#66a61e"]
    for idx in range(r):
        ax2.plot(nus_b, tracks_b[:, idx], color=c5[idx], lw=2.0, label=rf"$x_{idx+1}(\nu)$", zorder=3)
    # Highlight exact root preservation at nu = 0, 1 and intermediate arch at nu = 0.5
    ax2.scatter([0.0, 1.0], [x4_exact, x4_exact], color="#e7298a", edgecolor="#111111", s=34, zorder=5)
    ax2.scatter([0.5], [x4_half], color="#e7298a", edgecolor="#111111", marker="^", s=36, zorder=5)
    ax2.scatter([0.0, 1.0], [x2_exact, x2_exact], color="#d95f02", edgecolor="#111111", s=34, zorder=5)
    ax2.annotate(r"$x_4(1)=x_4(0)=0.4213$", xy=(1.0, x4_exact), xytext=(1.22, 0.448),
                 fontsize=7.6, color="#a81362", arrowprops=dict(arrowstyle="->", color="#a81362", lw=0.8))
    ax2.annotate(r"$x_2(1)=x_2(0)=0.2114$", xy=(1.0, x2_exact), xytext=(1.22, 0.242),
                 fontsize=7.6, color="#a84300", arrowprops=dict(arrowstyle="->", color="#a84300", lw=0.8))
    for nu_mark, lbl, col in [(0.0, r"Jacobi $\beta=\infty$", "#111111"),
                              (0.5, r"$\beta=4$", "#984ea3"),
                              (1.0, r"$\beta=2$", "#1f78b4"),
                              (2.0, r"$\beta=1$", "#e31a1c")]:
        ax2.axvline(nu_mark, color=col, ls="--", lw=1.0, alpha=0.72, zorder=2)
        y_pos = 0.305 if nu_mark > 0 else 0.355
        ax2.text(nu_mark + 0.045, y_pos, lbl, color=col, fontsize=8.2, rotation=90, va="top")
    ax2.set_title(r"(b) Two-Projection $\chi_{10,5,5}^{(\beta)}(x)$: Jacobi Degeneracy Splitting")
    ax2.set_xlabel(r"Inverse Dyson index $\nu = 2/\beta$")
    ax2.set_ylabel(r"Positive roots $x_k(\nu)$ of $\chi_{10,5,5}^{(\beta)}(x)$")
    ax2.set_xlim(-0.08, 2.55)
    ax2.set_ylim(0.06, 0.53)
    ax2.set_yticks(np.arange(0.10, 0.55, 0.05))
    ax2.set_yticks(np.arange(0.075, 0.53, 0.025), minor=True)
    ax2.grid(True, which="major", alpha=0.30)
    ax2.grid(True, which="minor", axis="y", alpha=0.14, ls=":")
    ax2.legend(loc="lower center", ncol=3, fontsize=8.0, framealpha=0.94)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_polya_schur_jacobi_interlacing.pdf")
    fig.savefig(FIG_DIR / "fig1_polya_schur_jacobi_interlacing.png")
    plt.close(fig)


# ============================================================================
# Figure 2: Clifford 3-Design Shattering (Complex & Real) & T-Doped Phase Transitions
# ============================================================================
def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.2))

    # Panel (a): k-layer exponential contraction |lambda(D)^k| vs 1/15 wall!
    ks = np.arange(0, 12)
    gates = [
        (r"$T \otimes I$ ($\lambda = 11/15$, $k^*=9$)", 11 / 15, "#d62728", "o"),
        (r"$\mathrm{CT}$ ($\lambda = 3/5$, $k^*=6$)", 3 / 5, "#ff7f0e", "s"),
        (r"$T \otimes T$ ($\lambda = 7/15$, $k^*=4$)", 7 / 15, "#9467bd", "^"),
        (r"$\mathrm{CS}, \mathrm{QFT}_4$ ($\lambda = 1/5$, $k^*=2$)", 1 / 5, "#1f77b4", "D"),
    ]
    for lbl, lam, col, mk in gates:
        vals = lam ** ks
        ax1.semilogy(ks, vals, color=col, marker=mk, ms=5.5, lw=1.9, label=lbl)
    ax1.axhline(1 / 15, color="#111111", ls="--", lw=1.5, label=r"Universal $S_4$ wall $\lambda_c = 1/15$")
    ax1.fill_between([-0.3, 11.3], 1e-4, 1 / 15, color="#2ca02c", alpha=0.10)
    ax1.fill_between([-0.3, 11.3], 1 / 15, 2.0, color="#d62728", alpha=0.07)
    ax1.text(8.9, 0.00038, "Universally Real-Rooted\n($\\gamma_{4,2}/\\gamma_{4,1}^2 \\leq 9$)", color="#1b5e20", fontsize=8.3, ha="center")
    ax1.text(5.8, 0.72, "Complex Shattering\n($\\Delta < 0$)", color="#8b0000", fontsize=8.3, ha="center")
    ax1.set_title(r"(a) Exact $k$-Layer Magic Decay $\lambda_k = \lambda(D)^k$ vs. Wall $1/15$")
    ax1.set_xlabel(r"Number of magic layers $k$ in $C_0 D C_1 \cdots D C_k$")
    ax1.set_ylabel(r"Magic defect $\lambda_k = \frac{5}{3}\gamma_{4,2}^{(k)} - 1$")
    ax1.set_xlim(-0.25, 11.25)
    ax1.set_ylim(2e-4, 1.8)
    ax1.set_xticks(ks)
    ax1.grid(True, which="both", alpha=0.25)
    ax1.legend(loc="lower left", fontsize=7.8, framealpha=0.93)

    # Panel (b): Bar/lollipop comparison of ratio gamma_{4,2}/gamma_{4,1}^2 across ensembles & 1-layer witnesses
    labels = [
        r"$D_{\mathrm{sup}}$" + "\n" + r"($\mathrm{CS}\,H^{\otimes 2}\mathrm{CS}$)",
        r"Haar $O(4)$",
        r"Haar $U(4)$",
        r"Householder" + "\n" + r"$H_{(1,1,1,0)}$",
        r"$D_{\mathrm{crit}}$" + "\n" + r"(knife-edge)",
        r"$\mathrm{CS}$ ($k=1$)",
        r"$T^{\otimes 2}$ ($k=1$)",
        r"$T{\otimes}I$ ($k=1$)",
        r"$\mathrm{Cl}_2$ ($k=0$)",
        r"$\mathrm{Cl}_2^{\mathbb{R}}$",
    ]
    ratios = [27 / 4, 81 / 10, 135 / 16, 71 / 8, 9.0, 81 / 8, 99 / 8, 117 / 8, 135 / 8, 81 / 4]
    bar_cols = ["#1b9e77", "#2b83ba", "#3288bd", "#66c2a5", "#fdae61",
                "#f46d43", "#e34a33", "#d73027", "#b2182b", "#67001f"]
    y_pos = np.arange(len(labels))
    ax2.barh(y_pos, ratios, color=bar_cols, edgecolor="#222222", lw=0.7, height=0.68)
    ax2.axvline(9.0, color="#111111", ls="--", lw=1.6)
    ax2.text(9.25, 0.3, r"Wall $= 9$", fontsize=8.8, fontweight="bold", color="#111111")
    exact_lbls = ["6.75", "8.10", "8.44", "8.88", "9.00", "10.125", "12.375", "14.625", "16.875", "20.25"]
    for idx, (val, txt) in enumerate(zip(ratios, exact_lbls)):
        if val <= 9.05:
            ax2.text(val - 0.30, idx, txt, va="center", ha="right", fontsize=7.9, color="#ffffff", fontweight="bold")
        else:
            ax2.text(val + 0.25, idx, txt, va="center", ha="left", fontsize=7.9, color="#111111")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.0)
    ax2.set_xlabel(r"Quartic ratio $\gamma_{4,2}^\mu / (\gamma_{4,1}^\mu)^2$")
    ax2.set_title(r"(b) $S_4$ Real-Rootedness Landscape: Super-Haar to Clifford")
    ax2.set_xlim(0.0, 23.8)
    ax2.grid(True, axis="x", alpha=0.25)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_clifford_magic_phase_transition.pdf")
    fig.savefig(FIG_DIR / "fig2_clifford_magic_phase_transition.png")
    plt.close(fig)


# ============================================================================
# Figure 3: Complex-Plane Root Portrait (Cl_2, Cl_3, D_crit, Haar U(4), D_sup)
#           & 2D Pauli Quartic Phase Space (J1, J2) Trajectory to Haar Fixed Point
# ============================================================================
def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): Complex roots of p_{Z_1} boxminus_4^mu p_{Z_1} across 5 regimes
    # c2 = 64/15, c4 = (64/15)*(1 + lam) => x^4 - (64/15) x^2 + (64/15)*(1 + lam) = 0
    regimes = [
        (r"Super-Haar $D_{\mathrm{sup}}$ ($\lambda=-1/5$)", -1 / 5, "#1b9e77", "s", 65),
        (r"Haar $U(4)$ ($\lambda=0$)", 0.0, "#1f78b4", "o", 55),
        (r"Knife-edge $D_{\mathrm{crit}}$ ($\lambda=+1/15$, double root)", 1 / 15, "#ff7f00", "D", 70),
        (r"$T\otimes I$, $k=1$ ($\lambda=11/15$)", 11 / 15, "#e31a1c", "^", 60),
        (r"Pure $\mathrm{Cl}_2$ ($\lambda=1$)", 1.0, "#6a3d9a", "X", 70),
    ]
    ax1.axhline(0, color="#555555", lw=0.8)
    ax1.axvline(0, color="#555555", lw=0.8)
    # Continuous branch curve as lam goes from -1/5 to 1
    lams_c = np.linspace(-0.2, 1.0, 400)
    for sign_x in [-1, 1]:
        re_p, im_p, re_m, im_m = [], [], [], []
        for lv in lams_c:
            rts = np.roots([1.0, 0.0, -64 / 15, 0.0, (64 / 15) * (1 + lv)])
            for rt in rts:
                if rt.real * sign_x >= -1e-9:
                    re_p.append(rt.real); im_p.append(rt.imag)
        ax1.scatter(re_p, im_p, s=1.2, color="#aaaaaa", alpha=0.45, zorder=1)

    for lbl, lv, col, mk, sz in regimes:
        rts = np.roots([1.0, 0.0, -64 / 15, 0.0, (64 / 15) * (1 + lv)])
        ax1.scatter(rts.real, rts.imag, color=col, marker=mk, s=sz, edgecolor="#111111", lw=0.6, zorder=4, label=lbl)
    ax1.set_title(r"(a) Complex Root Bifurcation of $p_{Z_1} \boxminus_4^{\mu} p_{Z_1}$ Across $\lambda$")
    ax1.set_xlabel(r"$\mathrm{Re}(x)$")
    ax1.set_ylabel(r"$\mathrm{Im}(x)$")
    ax1.set_xlim(-2.4, 2.4)
    ax1.set_ylim(-1.15, 1.15)
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="lower center", fontsize=7.6, framealpha=0.92)

    # Panel (b): 2D Pauli Quartic (J1, J2) phase-space trajectories converging to Haar fixed point (3/14, 3/28)
    # Wall line: J1 - 2 J2 = 1/15 => J2 = (J1 - 1/15)/2; Haar line: J1 - 2 J2 = 0 => J2 = J1/2
    j1_grid = np.linspace(0.0, 1.05, 200)
    ax2.plot(j1_grid, j1_grid / 2.0, color="#1f78b4", ls=":", lw=1.4, label=r"Haar manifold $J_1 - 2 J_2 = 0$")
    ax2.plot(j1_grid, (j1_grid - 1 / 15) / 2.0, color="#111111", ls="--", lw=1.5, label=r"$S_4$ wall $J_1 - 2 J_2 = 1/15$")
    ax2.fill_between(j1_grid, np.maximum(0.0, (j1_grid - 1 / 15) / 2.0), 0.25, color="#2ca02c", alpha=0.10)

    # Exact transfer trajectories from (1, 0) for T x I, T x T, CS, and D_sup (oscillating!)
    trajs = [
        (r"$T\otimes I$ ($k=0..9$)", np.array([[19/30, -1/5], [-1/20, 19/30]]), np.array([1/10, 1/20]), "#d62728", "o"),
        (r"$T\otimes T$ ($k=0..5$)", np.array([[23/60, -1/6], [-1/24, 23/60]]), np.array([3/20, 3/40]), "#9467bd", "^"),
        (r"$\mathrm{CS}$ ($k=0..4$)", np.array([[1/4, 1/10], [1/40, 1/4]]), np.array([3/20, 3/40]), "#1f77b4", "D"),
    ]
    for lbl, A, b, col, mk in trajs:
        pts = [np.array([1.0, 0.0])]
        v = pts[0].copy()
        for _ in range(9):
            v = A @ v + b
            pts.append(v.copy())
        pts = np.array(pts)
        ax2.plot(pts[:, 0], pts[:, 1], color=col, marker=mk, ms=4.5, lw=1.7, label=lbl)
    # Mark Haar fixed point (3/14, 3/28) and pure Clifford (1, 0)
    ax2.scatter([3 / 14], [3 / 28], color="#1f78b4", marker="*", s=160, edgecolor="#111111", zorder=6, label=r"Haar fixed point $(3/14, 3/28)$")
    ax2.scatter([1.0], [0.0], color="#6a3d9a", marker="X", s=90, edgecolor="#111111", zorder=6)
    ax2.text(0.96, -0.009, r"$\mathrm{Cl}_2$ $(1,0)$", fontsize=8.2, ha="right", color="#6a3d9a")
    ax2.set_title(r"(b) 2D Pauli Quartic Flow $(J_1, J_2) \to (3/14, 3/28)$")
    ax2.set_xlabel(r"Quartic stabilizer norm $J_1 = \mathrm{E}[\sum_a v_a^4]$")
    ax2.set_ylabel(r"Commuting-pair norm $J_2 = \mathrm{E}[\sum_{[a,b]=0} v_a^2 v_b^2]$")
    ax2.set_xlim(0.14, 1.05)
    ax2.set_ylim(-0.012, 0.145)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="upper right", fontsize=7.5, framealpha=0.93)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_root_bifurcation_and_pauli_flow.pdf")
    fig.savefig(FIG_DIR / "fig3_root_bifurcation_and_pauli_flow.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 figures (PDF + PNG, 300 DPI) in", FIG_DIR)
