"""Frozen settings for the aftershock scan and relocation (sequence/PLAN.md)."""

MAINSHOCK_ID = "ci41581136"
MAINSHOCK_LAT = 33.85717
MAINSHOCK_LON = -118.45983
MAINSHOCK_TIME = "2026-11-28T17:30:29.730"

# ---------------------------------------------------------------- Part A: aftershock scan
CATALOG_START = "2026-11-01"
CATALOG_END = "2026-12-14"
CATALOG_RADIUS_KM = 10.0
WINDOW_A = ("2026-11-28T18:30:29.730", "2026-12-12T00:00:00")
A_DAYS = [f"2026-11-{d:02d}" for d in (28, 29, 30)] + [f"2026-12-{d:02d}" for d in range(1, 12)]
A_PREV_TAIL = "2026-11-27"          # last 120 s, so 28 Nov starts without a data edge
A_NEXT_TAIL = "2026-12-12"          # first 120 s, so 11 Dec ends without a data edge
TIME_BINS_H = [1, 6, 24, 72]      # bin edges in hours after the mainshock; the last bin runs to the end of A
CLIP_COUNTS = 7.5e6                 # 90% of 24-bit full scale

# ---------------------------------------------------------------- Part B: relocation
RELOC_RADIUS_KM = 6.0
RELOC_DEPTH_KM = (5.0, 25.0)
RELOC_START = "2026-11-20T00:00:00"
RELOC_END = "2026-12-12T00:00:00"
PICK_STATION_RADIUS_KM = 100.0
CC_STATION_RADIUS_KM = 60.0
CC_CHANNELS = "HH?"
CC_WINDOW = (-5.0, 35.0)            # seconds relative to origin
CC_BAND = (1.5, 15.0)
CC_P_WIN = (-0.2, 1.0)
CC_S_WIN = (-0.2, 1.4)
CC_MAXLAG = 0.25
CC_MIN = 0.70

PH2DT = dict(MINWGHT=0, MAXDIST=100, MAXSEP=3, MAXNGH=20, MINLNK=8, MINOBS=8, MAXOBS=60)

# Hadley-Kanamori (1977) southern California P model: layer tops (km) and velocities (km/s).
MODEL_TOP = [0.0, 5.5, 16.0, 32.0]
MODEL_VP = [5.5, 6.3, 6.7, 7.8]
# Second model for the sensitivity test: a 3 km slow layer on top.
MODEL2_TOP = [0.0, 3.0, 5.5, 16.0, 32.0]
MODEL2_VP = [4.5, 5.5, 6.3, 6.7, 7.8]
VPVS = 1.73
# Not pre-registered: a smooth-gradient version of the primary model in 1 km layers (HypoDD allows
# at most 50 layers), linear through the layer midpoints 2.75, 10.75 and 24 km; 7.8 km/s below 32 km.
MODEL3_TOP = [float(i) for i in range(32)] + [32.0]
MODEL3_VP = [round(float(__import__("numpy").interp(i + 0.5, [0, 2.75, 10.75, 24, 32], [5.5, 5.5, 6.3, 6.7, 6.7])), 4)
             for i in range(32)] + [7.8]

# HypoDD weighting sets: NITER WTCCP WTCCS WRCC WDCC WTCTP WTCTS WRCT WDCT (DAMP chosen by rule)
HYPODD_SETS = [
    (4, 0.01, 0.01, -9, -9, 1.0, 0.5, -9, -9),
    (4, 0.01, 0.01, -9, -9, 1.0, 0.5, 6, 4),
    (4, 1.0, 0.5, 6, 2, 0.01, 0.005, 6, 4),
    (4, 1.0, 0.5, 6, 1, 0.01, 0.005, 6, 4),
]
DAMP_CHOICES = [20, 40, 70, 100, 150]
MAX_COND = 80

# Preferred moment tensor (CI TMTS, Mw 5.01): nodal planes computed from the tensor here.
NODAL_PLANES = {"NP_NE": (312.9, 50.9), "NP_S": (95.0, 45.8)}
NODAL_PLANES_OTHER = {"us_Mww": [(303.3, 43.2), (106.2, 48.1)], "us_Mwr": [(101.2, 45.9), (306.3, 46.9)]}

PLANARITY_MAX = 0.25
ANGLE_MAX = 25.0
REPLICATE_AGREEMENT = 0.95
JACKKNIFE_MIN_FRACTION = 0.05
# Deviation 3: no station reaches 5% of the observations, so drop each of the ten busiest in turn,
# plus one run without the southern offshore stations.
JACKKNIFE_TOP = 10
OFFSHORE_SOUTH = ["CIA", "AVC", "SCI2"]
N_BOOTSTRAP = 50
SEED = 20261214
SPOTCHECK_N = 400
