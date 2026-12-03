"""Plot formal sky-position covariance before and after adding September 2022."""
import argparse
import json
from pathlib import Path

from matplotlib import pyplot as plt
from matplotlib.patches import Ellipse
import numpy as np


def tangent(delta, center):
    result = (np.array(delta)-center)*3600
    result[0] *= np.cos(np.deg2rad(center[1]))
    return result


def ellipse(ax, xy, cov, color, label):
    values,vectors = np.linalg.eigh(cov)
    v = vectors[:,-1]
    angle = np.rad2deg(np.arctan2(v[1],v[0]))
    ax.add_patch(Ellipse(xy,*reversed(2*np.sqrt(values)),angle=angle,fill=False,
                         linewidth=2,color=color,label=label))
    ax.scatter(*xy,color=color,marker="+",s=64,zorder=3)


def main(input_path,output):
    payload = json.loads(input_path.read_bytes())
    base = payload["catalog_only"]["archive_predictions"]
    with_sep = payload["catalog_plus_september"]["archive_predictions"]
    fig,axes = plt.subplots(1,2,figsize=(9,4.45),layout="constrained")
    for ax,index,title in zip(axes,(0,-1),("15 Sep 2022 · DECam","13 Aug 2030 · geocentric")):
        prior,updated = base[index],with_sep[index]
        center = np.array(prior["prediction_ra_dec_deg"])
        ellipse(ax,(0,0),prior["sky_covariance_arcsec2"],"#365f91","Catalog only")
        ellipse(ax,tangent(updated["prediction_ra_dec_deg"],center),updated["sky_covariance_arcsec2"],
                "#a9492d","Catalog + September")
        if index==0:
            xy = prior["observed_minus_predicted_arcsec_xy"]
            ax.errorbar(*xy,xerr=.20,yerr=.20,marker="o",color="#262529",linestyle="none",
                        markersize=4,capsize=3,label="September measurement")
        ax.autoscale()
        ax.margins(.18)
        ax.set_aspect("equal",adjustable="datalim")
        ax.set_title(title)
        ax.set_xlabel("RA displacement × cos Dec (arcsec)")
        ax.set_ylabel("Dec displacement (arcsec)")
        ax.grid(alpha=.18)
    axes[0].legend(loc="upper left",fontsize=8)
    fig.suptitle("2023 PZ4 · Predicted sky positions and formal covariance",fontsize=14,weight="bold")
    fig.supxlabel("Ellipses have Mahalanobis radius 1. The 2030 panel shows one forecast epoch.",fontsize=9)
    fig.savefig(output,dpi=180,facecolor="white")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path)
    p.add_argument("output",type=Path)
    a=p.parse_args()
    main(a.input,a.output)
