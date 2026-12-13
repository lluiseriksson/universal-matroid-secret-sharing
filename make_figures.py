#!/usr/bin/env python3
"""Generate publication-quality vector PDF figures for Universal Matroid Secret Sharing."""
import json
import os
from collections import Counter, defaultdict
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

BASE = "/srv/work/pc-main/scout-c74/universal-matroid-ss"
CERT_DIR = os.path.join(BASE, "certificates")
FIG_DIR = os.path.join(BASE, "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Colorblind-safe Okabe-Ito palette
C_BLUE = "#0072B2"
C_ORANGE = "#E69F00"
C_VERM = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_SKY = "#56B4E9"
C_GRAY = "#666666"
C_DARK = "#222222"


def make_fig1_goldilocks():
    vs = json.load(open(os.path.join(CERT_DIR, "cert_Vstar.json")))
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), gridspec_kw={"width_ratios": [1.18, 1.0]})

    # Panel A: Catalytic synergy & Goldilocks comparison
    labels = [
        r"Solo $B_{\mathrm{cond}}$ (10v, catalytic)",
        r"Solo $B_{\mathrm{uncond}}$ (12v, $m=1$)",
        r"Solo $B_{2c}$ (12v, $m=2$)",
        r"RM-Duality $B_{\mathrm{uncond}} \cap B_{2c}$",
        r"All 6 subsets $Z \subsetneq \{1,2,4\}$",
        r"All 7 supersets $Z \supsetneq \{1,2,4\}$",
        r"Coupled $B_{\mathrm{uncond}} \cap B_{\mathrm{cond}}$ ($Z^*=\{1,2,4\}$)",
    ]
    vals = [1.0, 9/8, 9/8, 9/8, 9/8, 9/8, 53/47]
    fracs = ["1 (trivial)", "9/8", "9/8", "9/8", "9/8 (all 6)", "9/8 (all 7)", "53/47 (record)"]
    colors = [C_SKY, C_GRAY, C_GRAY, C_ORANGE, C_VERM, C_VERM, C_GREEN]

    y = np.arange(len(labels))
    bars = ax1.barh(y, [v - 0.98 for v in vals], left=0.98, height=0.60, color=colors, edgecolor=C_DARK, linewidth=0.7)
    ax1.axvline(9/8, color=C_VERM, linestyle="--", linewidth=1.1, alpha=0.85, label=r"Standing barrier $9/8 = 1.125$")
    ax1.axvline(53/47, color=C_GREEN, linestyle=":", linewidth=1.2, alpha=0.9, label=r"New record $53/47 \approx 1.12766$")
    ax1.set_yticks(y)
    ax1.set_yticklabels(labels)
    ax1.set_xlim(0.98, 1.158)
    ax1.set_xlabel(r"Exact Certified LP Optimum $\mathrm{opt}(\mathcal{P})$ on Dual Vámos $V^*$")
    ax1.set_title("(a) Catalytic Synergy & Barrier Collapse on $V^*$")
    ax1.grid(axis="x", linestyle=":", alpha=0.35)
    for bar, v, ftxt in zip(bars, vals, fracs):
        ax1.text(v + 0.0022, bar.get_y() + bar.get_height()/2, ftxt,
                 va="center", ha="left", fontsize=8.3,
                 fontweight="bold" if "53/47" in ftxt else "normal",
                 color=C_GREEN if "53/47" in ftxt else C_DARK)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: Goldilocks Conditioning-Set Lattice by |Z|
    g_by_sz = defaultdict(list)
    for g in vs["goldilocks_barriers"]:
        g_by_sz[len(g["Z"])].append(g["Z"])
    # Add Z* = [1,2,4] at size 3
    sizes = [1, 2, 3, 4, 5, 6]
    ys_bar = [9/8, 9/8, 53/47, 9/8, 9/8, 9/8]
    counts = [len(g_by_sz[1]), len(g_by_sz[2]), 1, len(g_by_sz[4]), len(g_by_sz[5]), len(g_by_sz[6])]
    pt_colors = [C_VERM, C_VERM, C_GREEN, C_VERM, C_VERM, C_VERM]

    ax2.plot(sizes, ys_bar, color=C_DARK, linewidth=1.2, linestyle="-", zorder=2, alpha=0.7)
    for s, v, cnt, col in zip(sizes, ys_bar, counts, pt_colors):
        ax2.scatter([s], [v], s=110 if s == 3 else 70, color=col, edgecolor=C_DARK, linewidth=0.9, zorder=4)
        if s == 3:
            ax2.annotate(r"$Z^* = \{1,2,4\}$" + "\n" + r"$53/47 \approx 1.12766$",
                         xy=(3, 53/47), xytext=(3.35, 1.12775),
                         fontsize=8.5, fontweight="bold", color=C_GREEN,
                         arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=1.0),
                         va="center")
        else:
            lbl = f"{cnt} set" if cnt == 1 else f"{cnt} sets"
            dy = -0.00055 if s in (1, 2, 4, 5) else -0.00055
            ax2.text(s, v + dy, f"9/8\n({lbl})", ha="center", va="top", fontsize=7.8, color=C_DARK)

    ax2.axhline(9/8, color=C_VERM, linestyle="--", linewidth=1.0, alpha=0.7)
    ax2.axvspan(0.6, 2.45, color=C_SKY, alpha=0.09, label="Under-conditioned (6 subsets)")
    ax2.axvspan(3.55, 6.4, color=C_ORANGE, alpha=0.09, label="Over-conditioned (7 supersets)")
    ax2.set_xticks(sizes)
    ax2.set_xticklabels([f"$|Z|={s}$" for s in sizes])
    ax2.set_xlim(0.55, 6.45)
    ax2.set_ylim(1.1235, 1.1292)
    ax2.set_xlabel(r"Conditioning Set Cardinality $|Z|$ around $Z^* = \{1,2,4\}$")
    ax2.set_ylabel(r"Exact Coupled LP Optimum $\mathrm{opt}(B_{\mathrm{uncond}} \cap B_Z)$")
    ax2.set_title(r"(b) Goldilocks Conditioning-Set Pruning Theorem")
    ax2.grid(axis="y", linestyle=":", alpha=0.35)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    plt.tight_layout(w_pad=2.0)
    out = os.path.join(FIG_DIR, "fig1_goldilocks_catalytic_Vstar.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig2_universal_142():
    duals = json.load(open(os.path.join(CERT_DIR, "universal_142_duals.json")))
    cls = json.load(open(os.path.join(CERT_DIR, "classification_39_142.json")))
    assert len(duals) == 142

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.4), gridspec_kw={"width_ratios": [1.0, 1.32]})

    # Panel A: Exact bound distribution across all 142 canonical ports
    cnt_by_bound = defaultdict(lambda: [0, 0, 0])  # [2c, prunedZY, 1c]
    for d in duals:
        f = Fraction(d["bound"][0], d["bound"][1])
        if "prunedZY" in d["tag"]:
            idx = 1
        elif "2c" in d["tag"]:
            idx = 0
        else:
            idx = 2
        cnt_by_bound[f][idx] += 1

    sorted_f = sorted(cnt_by_bound.keys())
    x = np.arange(len(sorted_f))
    c_2c = [cnt_by_bound[f][0] for f in sorted_f]
    c_pr = [cnt_by_bound[f][1] for f in sorted_f]
    c_1c = [cnt_by_bound[f][2] for f in sorted_f]
    flabels = [f"${f.numerator}/{f.denominator}$\n({float(f):.4f})" for f in sorted_f]

    ax1.bar(x, c_2c, width=0.58, color=C_BLUE, edgecolor=C_DARK, linewidth=0.7, label="12v Two-Copy Block (78 ports)")
    ax1.bar(x, c_pr, bottom=c_2c, width=0.58, color=C_GREEN, edgecolor=C_DARK, linewidth=0.7, label="12v+10v Pruned Catalytic Coupling (61 ports)")
    bot2 = [a + b for a, b in zip(c_2c, c_pr)]
    ax1.bar(x, c_1c, bottom=bot2, width=0.58, color=C_ORANGE, edgecolor=C_DARK, linewidth=0.7, label="12v Single-Copy Block (3 ports)")
    for xi, n1, n2, n3 in zip(x, c_2c, c_pr, c_1c):
        tot = n1 + n2 + n3
        ax1.text(xi, tot + 1.3, f"{tot}", ha="center", va="bottom", fontsize=8.5, fontweight="bold", color=C_DARK)
    ax1.set_xticks(x)
    ax1.set_xticklabels(flabels, fontsize=7.4)
    ax1.set_ylabel("Number of Canonical Ports (Total = 142)")
    ax1.set_ylim(0, max(a + b + c for a, b, c in zip(c_2c, c_pr, c_1c)) * 1.38)
    ax1.set_title("(a) Exact Certified Bounds Across All 142 Ports")
    ax1.grid(axis="y", linestyle=":", alpha=0.35)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel B: Per-matroid min & max bound across all 39 matroids
    by_mid = defaultdict(list)
    for d in duals:
        by_mid[d["matroid_id"]].append(Fraction(d["bound"][0], d["bound"][1]))
    mids = sorted(by_mid.keys())
    mins = [float(min(by_mid[m])) for m in mids]
    maxs = [float(max(by_mid[m])) for m in mids]

    ax2.axhline(9/8, color=C_VERM, linestyle="--", linewidth=1.2, label=r"BBFP (2021) Thm. 5.1 floor $9/8 = 1.1250$")
    ax2.axhline(53/47, color=C_GREEN, linestyle="-", linewidth=1.2, alpha=0.9, label=r"New universal floor $53/47 \approx 1.1277$")
    ax2.axhline(561/491, color=C_BLUE, linestyle=":", linewidth=0.9, alpha=0.7, label=r"Vámos $V_0$ bound $561/491 \approx 1.1426$")
    for i, m in enumerate(mids):
        ax2.plot([i, i], [mins[i], maxs[i]], color=C_GRAY, linewidth=1.0, alpha=0.75, zorder=2)
    ax2.scatter(range(39), mins, s=24, color=C_GREEN, edgecolor=C_DARK, linewidth=0.5, zorder=4, label="Min port bound of $M_i$")
    ax2.scatter(range(39), maxs, s=24, color=C_BLUE, marker="s", edgecolor=C_DARK, linewidth=0.5, zorder=4, label="Max port bound of $M_i$")

    # Dynamically annotate Vamos (n_ch=5) and AG(3,2)' (n_ch=13)
    m_ch = {m["matroid_id"]: len(m["ch_masks"]) for m in cls["matroids"]}
    # Sort matroids by (n_ch, matroid_id) for clean monotonic display!
    mids = sorted(by_mid.keys(), key=lambda m: (m_ch[m], m))
    mins = [float(min(by_mid[m])) for m in mids]
    maxs = [float(max(by_mid[m])) for m in mids]
    # Re-plot cleanly in sorted order
    ax2.cla()
    ax2.axhline(9/8, color=C_VERM, linestyle="--", linewidth=1.2, label=r"BBFP (2021) Thm. 5.1 floor $9/8 = 1.1250$")
    ax2.axhline(53/47, color=C_GREEN, linestyle="-", linewidth=1.2, alpha=0.9, label=r"New universal floor $53/47 \approx 1.1277$")
    ax2.axhline(561/491, color=C_BLUE, linestyle=":", linewidth=0.9, alpha=0.7, label=r"Vámos $V_0$ bound $561/491 \approx 1.1426$")
    for i, m in enumerate(mids):
        ax2.plot([i, i], [mins[i], maxs[i]], color=C_GRAY, linewidth=1.0, alpha=0.75, zorder=2)
    ax2.scatter(range(39), mins, s=24, color=C_GREEN, edgecolor=C_DARK, linewidth=0.5, zorder=4, label="Min port bound of $M_i$")
    ax2.scatter(range(39), maxs, s=24, color=C_BLUE, marker="s", edgecolor=C_DARK, linewidth=0.5, zorder=4, label="Max port bound of $M_i$")
    idx_v8 = [i for i, m in enumerate(mids) if m_ch[m] == 5][0]
    idx_ag = [i for i, m in enumerate(mids) if m_ch[m] == 13][0]
    ax2.annotate(r"$V_8$ ($V^*, V_0$)", xy=(idx_v8, mins[idx_v8]), xytext=(idx_v8 + 2.5, 1.1260),
                 fontsize=7.8, color=C_DARK, arrowprops=dict(arrowstyle="->", lw=0.7, color=C_DARK))
    ax2.annotate(r"$AG(3,2)'$ ($A, A^*$)", xy=(idx_ag, maxs[idx_ag]), xytext=(idx_ag - 10.5, maxs[idx_ag] - 0.0018),
                 fontsize=7.8, color=C_DARK, arrowprops=dict(arrowstyle="->", lw=0.7, color=C_DARK))

    ax2.set_xlabel(r"Canonical Minimal Non-Ingleton 8-Point Matroid Index $M_0, \dots, M_{38}$ (sorted by $|\mathcal{H}|$)")
    ax2.set_ylabel(r"Exact Certified Bound $\sigma(\Gamma) \geq \cdot$")
    ax2.set_xlim(-1.2, 39.5)
    ax2.set_ylim(1.1235, max(maxs) + 0.0065)
    ax2.set_title("(b) All 39 Minimal Non-Ingleton Matroids Strictly Beat $9/8$")
    ax2.grid(axis="y", linestyle=":", alpha=0.35)
    ax2.legend(loc="upper left", fontsize=7.1, frameon=True, framealpha=0.94, ncol=2)

    plt.tight_layout(w_pad=2.0)
    out = os.path.join(FIG_DIR, "fig2_universal_142_ports.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig3_fhat_and_landscape():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.3), gridspec_kw={"width_ratios": [0.95, 1.35]})

    # Panel A: Fhat Cross-Violation Coupling + Ingleton Equalization (incl. BF 2025 38/33!)
    cats = [r"Solo $B_{\mathrm{sec}}$" + "\n(12v)",
            r"Solo $B_G$" + "\n(Gürp. 2024)",
            "BF (2025)\n4-AK",
            r"$B_G \cap B_{\mathrm{sec}}$" + "\n(This Work)"]
    vals = [8/7, 23/20, 38/33, 144/125]
    lbls = [r"$8/7$", r"$23/20$", r"$38/33$", r"$144/125$"]
    cols = [C_SKY, C_ORANGE, C_PURPLE, C_GREEN]
    x = np.arange(4)
    bars = ax1.bar(x, [v - 1.135 for v in vals], bottom=1.135, width=0.56, color=cols, edgecolor=C_DARK, linewidth=0.8)
    for bar, v, t in zip(bars, vals, lbls):
        ax1.text(bar.get_x() + bar.get_width()/2, v + 0.0005, t,
                 ha="center", va="bottom", fontsize=8.2,
                 fontweight="bold" if "144/125" in t else "normal",
                 color=C_GREEN if "144/125" in t else C_DARK)
    ax1.axhline(38/33, color=C_PURPLE, linestyle="--", linewidth=1.0, alpha=0.85)
    # Inset annotation box for Ingleton equalization
    eq_box = (
        "Exact Primal Equalization\n"
        r"at $R = 144/125$:" + "\n"
        r"$\mathrm{Ing}(04,37;15,26) = -\frac{68}{125}$" + "\n"
        r"$\mathrm{Ing}(14,27;05,36) = -\frac{68}{125}$"
    )
    ax1.text(0.03, 0.95, eq_box, transform=ax1.transAxes, va="top", ha="left", fontsize=7.8,
             bbox=dict(boxstyle="round,pad=0.38", facecolor="#f7faf8", edgecolor=C_GREEN, linewidth=0.9))
    ax1.set_xticks(x)
    ax1.set_xticklabels(cats, fontsize=8.3)
    ax1.set_ylim(1.135, 1.1565)
    ax1.set_ylabel(r"Exact Certified LP Optimum on $\hat{F}$")
    ax1.set_title(r"(a) Cross-Violation Coupling on $\hat{F}$")
    ax1.grid(axis="y", linestyle=":", alpha=0.35)

    # Panel B: Complete 9-Port Classic Matroid Landscape (FKMP 2020 -> Gurpinar 2024 -> Cycle 73 -> This Work)
    ports = [r"$V^*$", r"$Q$", r"$F$", r"$A$", r"$V_0$", r"$F^*$", r"$Q^*$", r"$\hat{F}$", r"$A^*$"]
    fkmp =  [9/8,  9/8,    9/8,    9/8,    33/29,   42/37, 33/29, 42/37,   33/29]
    gurp =  [9/8,  17/15,  17/15,  57/50,  561/491, 8/7,   8/7,   38/33,   52/45]
    best =  [53/47, 67/59, 25/22,  202/177, 561/491, 8/7,  8/7,   144/125, 52/45]
    src_tag = ["this", "c73", "c73", "c73", "prev", "prev", "prev", "this", "prev"]

    xp = np.arange(len(ports))
    w = 0.27
    ax2.bar(xp - w, [v - 1.09 for v in fkmp], bottom=1.09, width=w, color="#cccccc", edgecolor=C_DARK, linewidth=0.6, label="FKMP (2020) / BBFP (2021)")
    ax2.bar(xp,     [v - 1.09 for v in gurp], bottom=1.09, width=w, color=C_ORANGE, edgecolor=C_DARK, linewidth=0.6, label="Gürpınar (2019–2024) / BF (2025)")
    b_cols = [C_GREEN if t == "this" else (C_BLUE if t == "c73" else "#e8e8e8") for t in src_tag]
    for i in range(len(ports)):
        if src_tag[i] in ("this", "c73"):
            ax2.bar(xp[i] + w, best[i] - 1.09, bottom=1.09, width=w, color=b_cols[i], edgecolor=C_DARK, linewidth=0.7)
            star = r"$\star$" if src_tag[i] == "this" else ""
            ax2.text(xp[i] + w, best[i] + 0.0012, star, ha="center", va="bottom", fontsize=11, color=C_GREEN, fontweight="bold")
        else:
            ax2.bar(xp[i] + w, best[i] - 1.09, bottom=1.09, width=w, color=C_ORANGE, alpha=0.35, edgecolor=C_DARK, linewidth=0.5, hatch="//")

    p_c73 = mpatches.Patch(facecolor=C_BLUE, edgecolor=C_DARK, label=r"Eriksson (2026, RM-Duality: $A,F,Q$)")
    p_this = mpatches.Patch(facecolor=C_GREEN, edgecolor=C_DARK, label=r"This Work ($V^*$: $53/47$, $\hat{F}$: $144/125$)")
    handles, hlabels = ax2.get_legend_handles_labels()
    ax2.legend(handles=handles + [p_c73, p_this], loc="upper left", fontsize=7.4, frameon=True, framealpha=0.94)

    ax2.set_xticks(xp)
    ax2.set_xticklabels(ports, fontsize=9.2)
    ax2.set_ylim(1.09, 1.175)
    ax2.set_ylabel(r"Best Certified Lower Bound $\sigma(\Gamma)$")
    ax2.set_title("(b) State-of-the-Art Lower Bounds Across All 9 Classic 8-Point Ports")
    ax2.grid(axis="y", linestyle=":", alpha=0.35)

    plt.tight_layout(w_pad=2.0)
    out = os.path.join(FIG_DIR, "fig3_fhat_equalization_and_landscape.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


if __name__ == "__main__":
    make_fig1_goldilocks()
    make_fig2_universal_142()
    make_fig3_fhat_and_landscape()
    print("ALL 3 FIGURES GENERATED SUCCESSFULLY!")