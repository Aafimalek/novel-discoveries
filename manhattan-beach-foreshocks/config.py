"""Frozen study settings. Pre-registered in PLAN.md before any waveform scan."""

MAINSHOCK_ID = "ci41581136"
MAINSHOCK_LAT = 33.85717
MAINSHOCK_LON = -118.45983
MAINSHOCK_TIME = "2026-11-28T17:30:29.730"   # ComCat preferred origin, Mw 5.01
M32_TIME = "2026-11-23T05:17:41.120"         # ComCat ci M3.2 at the mainshock location

CATALOG_START = "2026-09-01"
CATALOG_END = "2026-12-13"
CATALOG_RADIUS_KM = 15.0

# Source volume used to choose templates and to count catalogued events.
TEMPLATE_RADIUS_KM = 3.0
TEMPLATE_DEPTH_KM = (8.0, 20.0)
TEMPLATE_START = "2026-10-01T00:00:00"
TEMPLATE_END = "2026-12-12T00:00:00"
TEMPLATE_EXCLUDE_AFTER_MAINSHOCK_S = 3600.0   # skip coda of the first hour
TEMPLATE_ISOLATION_S = 15.0                    # no other catalogued event within +-15 s

NETWORK = "CI"
STATIONS = ["PDR", "LAF", "RPV", "BHP", "LCG", "SMF2", "WTT2", "FMP"]
CHANNELS = ["BHZ", "BHN", "BHE"]
FDSN = "SCEDC"

FREQMIN, FREQMAX = 2.0, 8.0
CORNERS = 4
SAMPLING_RATE = 20.0          # Hz after decimation
PRE_PICK_S = 0.5
WINDOW_S = 3.0
NOISE_WINDOW_S = 5.0          # ends 0.5 s before P
MIN_CHANNEL_SNR = 3.0
MIN_TEMPLATE_CHANNELS = 8
VP_VS = 1.73                  # only for a missing S pick

MAD_MULTIPLIER = 9.0
MIN_CHANNELS_AT_DETECTION = 8
PEAK_SEPARATION_S = 2.0       # one detection per template per 2 s
ASSOCIATION_S = 2.0           # merge detections from different templates

# Scan windows (UTC). C is F+B shifted 42 days earlier (same weekdays and clock hours).
WINDOWS = {
    "B": ("2026-11-16T00:00:00", "2026-11-23T04:17:41.120"),
    "F": ("2026-11-23T04:17:41.120", "2026-11-28T17:30:29.730"),
    "C": ("2026-10-05T00:00:00", "2026-10-17T17:30:29.730"),
}
# Days whose last 120 s are fetched so the first scan day of each window has no data edge.
PREVIOUS_DAY_TAILS = ["2026-11-15", "2026-10-04"]
SCAN_DAYS = (
    [f"2026-11-{d:02d}" for d in range(16, 29)]
    + [f"2026-10-{d:02d}" for d in range(5, 18)]
)
