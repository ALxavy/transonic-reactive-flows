"""Recreate the Chinese thesis figures from the archived tables.

Install Matplotlib 3.8 or newer, Times New Roman and SimSun.  The plotting
routine uses only stored samples and interval endpoints, never a fitted curve.
"""
import argparse
import csv
from decimal import Decimal
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.font_manager import findfont
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

INK = "#162839"
TEAL = "#005867"
RUST = "#93431C"
SHADE = "#D7E6E8"
TARGET = 2.331


def records(directory, filename):
    with (directory / filename).open(encoding="utf8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def common(axis):
    axis.spines[["top", "right"]].set_visible(False)
    axis.set_axisbelow(True)
    axis.grid(axis="y", color="#D5DADC", linewidth=.5)
    axis.tick_params(axis="both", length=2.5, width=.65, pad=3)
    axis.axhline(0, color=INK, lw=.85, linestyle=(0, (4, 2.6)), zorder=2)


def legend(fig, handles):
    fig.legend(handles=handles, loc="upper center", ncol=len(handles),
               bbox_to_anchor=(.524, .985), fontsize=10, frameon=False,
               borderaxespad=0, handlelength=1.65, handletextpad=.6,
               columnspacing=2.2, borderpad=.25)


def save(fig, fname):
    fig.savefig(fname, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def comparison(data, output):
    curves = records(data, "atlas_curves.tsv")
    phases = {row["threshold"]: row for row in records(data, "phase_index.tsv")}
    # Take the conservative interior bounds of the shared interval.
    lower = float(phases["oxygen_m1"]["hi"])
    upper = float(phases["oxygen_M1"]["lo"])
    assert float(phases["Pf"]["hi"]) < lower < TARGET < upper < float(phases["age_M1"]["lo"])
    fig, axes = plt.subplots(1, 2, figsize=(6, 2.5), sharey=True)
    fig.subplots_adjust(left=.108, right=.979, top=.767, bottom=.201, wspace=.102)

    # Horizontal ticks give the actual progress X on a square-root scale.
    # The ordinate is asinh of 1e4 times the pressure difference.
    # Both maps are strictly increasing, preserving the crossings.
    def ordinate(pressure):
        return math.asinh((pressure - TARGET) * 1e4)

    for axis, network, desc, table, color in zip(
        axes, ("age", "oxygen"), ("(a)  一级反应链", "(b)  共享氧化剂反应链"),
        ("many_roots.tsv", "oxi_roots.tsv"), (TEAL, RUST)
    ):
        rows = [r for r in curves if r["network"] == network and float(r["X"]) <= 121]
        roots = records(data, table)
        assert len(roots) == 11
        x = [math.sqrt(float(row["X"])) for row in rows]
        p = [ordinate(float(row["P"])) for row in rows]
        centers = [math.sqrt(.5 * (float(r["X_lo"]) + float(r["X_hi"]))) for r in roots]
        assert 0 < centers[0] < centers[-1] < x[-1]
        assert sum(left * right < 0 for left, right in zip(p, p[1:])) == 11
        axis.axhspan(ordinate(lower), ordinate(upper), color=SHADE, lw=0, zorder=0)
        common(axis)
        axis.plot(x, p, color=color, lw=1.22, zorder=3)
        axis.scatter(centers, [0]*11, s=16, facecolor="white", edgecolors=INK, linewidth=1., zorder=4)
        axis.set_title(desc, pad=5, fontsize=10.7)
        axis.set_xlim(0, 11)
        axis.set_ylim(-5.9, 6.6)
        xticks = [0, 4, 16, 36, 64, 100]
        axis.set_xticks([math.sqrt(v) for v in xticks], xticks)
        axis.set_xlabel(r"出口反应进度 $X$（平方根刻度）",fontfamily='SimSun', labelpad=3.5)
    yticks = [-4, -2, 0, 2, 4, 6]
    axes[0].set_yticks(yticks, [str(v).replace("-", "−") for v in yticks])
    axes[0].set_ylabel(r"$\mathrm{arsinh}\, \{10^4[\hat{P}(X)-2.331]\}$", labelpad=3)
    legend(fig, [Patch(facecolor=SHADE, label="共同十一解区间"),
                 Line2D([], [], color=INK, ls="--", lw=.85, label=r"$p_e=2.331$"),
                 Line2D([], [], color=INK, marker="o", markerfacecolor="white",
                        ls="", markersize=4.3, label="交点")])
    save(fig, output / "comparison.pdf")


def band(data, output):
    samples = records(data, "coexist_chart.tsv")
    roots = records(data, "coexist_roots.tsv")
    assert len(roots) == 11
    fig, axis = plt.subplots(figsize=(6, 2.75))
    fig.subplots_adjust(left=.108, right=.983, top=.878, bottom=.199)
    axis.axhspan(-4, 4, color=SHADE, lw=0, zorder=0)
    common(axis)
    axis.plot([float(r["x_e5"]) for r in samples], [float(r["diff_e8"]) for r in samples],
              color=INK, lw=1.34, zorder=3)
    for i, r in enumerate(roots, 1):
        # At the central pressure, x=1-kappa at every intersection.
        x = float((Decimal(1) - Decimal(r["kappa"])) * 10**5)
        assert int(r["order"]) == i and x == i-6
        color, marker = (TEAL, "o") if i % 2 else (RUST, "^")
        axis.scatter([x], [0], s=37, c=color, marker=marker,
                     edgecolor="white", linewidth=.6, zorder=4)
        axis.annotate(str(i), (x, 0), xytext=(8, 7.5 if i % 2 else -9),
                      textcoords="offset points", ha="center", va="center",
                      color=color, fontsize=9.5, weight="bold")
    axis.set_xticks(range(-6, 7))
    axis.set_yticks([-12, -8, -4, 0, 4, 8, 12])
    axis.set_xlim(-6, 6)
    axis.set_ylim(-14, 14)
    axis.set_ylabel(r"出口压力差 $(P(s)-P_*)\times 10^8$",fontfamily='SimSun', labelpad=4)
    axis.set_xlabel(r"等压坐标 $x\times 10^5$",fontfamily='SimSun', labelpad=3.5)
    legend(fig, [Patch(facecolor=SHADE, label="十一解区间"),
                 Line2D([], [], color=INK, ls="--", lw=.85, label=r"$p_e=P_*$"),
                 Line2D([], [], marker="o", color=TEAL, label="平台根", ls="", markersize=5.4),
                 Line2D([], [], marker="^", color=RUST, label="过渡根", ls="", markersize=5.8)])
    save(fig, output / "band.pdf")


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=root.parent / "复算" / "单步及相图" / "data")
    parser.add_argument("--output", type=Path, default=root / "figures")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for family in ("Times New Roman", "SimSun"):
        findfont(family, fallback_to_default=False)
    plt.rcParams.update({"font.family": ["Times New Roman", "SimSun"], "font.size": 10.5,
                         "pdf.fonttype": 42, "axes.linewidth": .65, "mathtext.fontset": "custom",
                         "mathtext.rm": "Times New Roman", "mathtext.it": "Times New Roman:italic",
                         "mathtext.bf": "Times New Roman:bold", "mathtext.fallback": "stix",
                         "path.simplify": False})
    comparison(args.data, args.output)
    band(args.data, args.output)

