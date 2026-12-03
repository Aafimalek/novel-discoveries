"""Generate the HIP 66074 profile plot and LaTeX quantities from the replay."""
import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent
PAPER = ROOT/"paper"
MODELS = [
    ("0.03-gp", "0.03 mas, correlated RV", "#156783", "-"),
    ("0.05-gp", "0.05 mas, correlated RV", "#a75232", "-"),
    ("0.08-gp", "0.08 mas, correlated RV", "#564c8e", "-"),
    ("0.05-white", "0.05 mas, white RV", "#36393b", "--"),
]


def evaluate(entries, mass):
    return min(entries, key=lambda row: abs(row["parameters"][4]-mass))


def quantities(results):
    main = results["fits"]["0.05-gp"]
    summary = main["best"]
    diff = lambda entry, n: evaluate(entry["profile"], n)["chi2"]-entry["best"]["chi2"]
    vals = {"JointMass": f"{summary['parameters'][4]:.2f}",
            "JointPeriod": f"{summary['parameters'][0]:.2f}",
            "JointEcc": f"{summary['parameters'][1]:.4f}",
            "JointK": f"{summary['k_m_s']:.1f}",
            "JointAxis": f"{summary['axis_mas']:.3f}",
            "NullDelta": f"{results['rv_modes'][0]['chi2']+main['null_sky_chi2']-summary['chi2']:.2f}",
            "NominalThree": f"{diff(main, 3):.1f}",
            "NominalFive": f"{diff(main, 5):.1f}",
            "NominalSeven": f"{diff(main, 7):.1f}",
            "ConservativeThree": f"{diff(results['fits']['0.08-gp'], 3):.1f}",
            "ConservativeFive": f"{diff(results['fits']['0.08-gp'], 5):.1f}",
            "ConservativeSeven": f"{diff(results['fits']['0.08-gp'], 7):.1f}",
            "FreeForecast": f"{results['sky_holdout']['free']['test_chi2']:.1f}",
            "HeavyForecast": f"{results['sky_holdout']['five_jupiters']['test_chi2']:.1f}",
            "HeldVisits": f"{results['sky_holdout']['free']['test_visits']}",
            "VelocityCount": str(results["rv_count"]),
            "GaiaVisits": str(results["gaia_visits"]),
            "GaiaCCD": str(results["gaia_ccds"])}
    return vals


def plot(results):
    fig, ax = plt.subplots(figsize=(4.7, 2.65), layout="constrained")
    ax.axvspan(3, 7, color="#b8b1a3", alpha=.20, label="Published mass range")
    for key, label, color, style in MODELS:
        entry = results["fits"][key]
        mass = np.array([row["parameters"][4] for row in entry["profile"]])
        delta = np.array([row["chi2"]-entry["best"]["chi2"] for row in entry["profile"]])
        ax.plot(mass, delta, style, color=color, lw=1.1, marker=".", ms=3.1, label=label)
    ax.axhline(3.84, color="#686868", linestyle=":", linewidth=.7)
    ax.set(xlabel=r"Companion mass ($M_{\mathrm{Jup}}$)", ylabel=r"Profile $\Delta\chi^2$",
           xlim=(.67, 7.12), ylim=(0, None))
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(frameon=False, fontsize=7.4, loc="upper left")
    fig.savefig(PAPER/"hip66074-profile.png", dpi=320)


if __name__ == "__main__":
    numbers = json.loads((ROOT/"results.json").read_text())
    macros = [f"\\newcommand{{\\{key}}}{{{value}}}" for key, value in quantities(numbers).items()]
    (PAPER/"numbers.tex").write_text("\n".join(macros)+"\n", encoding="ascii", newline="\n")
    plot(numbers)
