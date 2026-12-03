#!/usr/bin/env python3
"""Print the SPOC Data Validation (DV) threshold-crossing-event fits for TIC 37500943 from MAST.
These are automated pipeline products, not published classifications."""
import re, subprocess
FILES = ["tess2018206190142-s0001-s0036-0000000037500943-00471_dvr.xml",
         "tess2018349182737-s0006-s0006-0000000037500943-00415_dvr.xml",
         "tess2018349182739-s0006-s0006-0000000037500943-00144_dvr.xml"]
for fn in FILES:
    s = subprocess.run(["curl", "-sS", "-L", "--fail",
                        f"https://mast.stsci.edu/api/v0.1/Download/file/?uri=mast:TESS/product/{fn}"],
                       capture_output=True, text=True, check=True).stdout
    seg = s[s.find("allTransitsFit"):][:20000]
    out = []
    for name in ("transitEpochBtjd", "orbitalPeriodDays", "transitDepthPpm", "transitDurationHours",
                 "planetRadiusEarthRadii", "minImpactParameter"):
        m = re.search(r'name="%s"[^>]*value="([^"]+)"' % name, seg)
        out.append(f"{name}={float(m.group(1)):.5g}")
    sus = re.search(r'suspectedEclipsingBinary="([^"]+)"', s).group(1)
    print(fn + ": " + ", ".join(out) + f", suspectedEclipsingBinary={sus}")
