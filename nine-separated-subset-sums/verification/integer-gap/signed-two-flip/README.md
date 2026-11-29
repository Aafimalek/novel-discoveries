# Signed two-flip square support for ID0/m=9

Assume the exact magnitude model used by the singleton sieve. The 32 absolute signed sums of six positive separated weights occupy nine fixed anchor slots and 23 occupied anonymous boxes, with one magnitude per slot. Write the sorted weights as x1 < x2 < ... < x6, let S be their total, and set d1=2x1, d2=2x2. The two largest noncentral magnitudes are S-d1 and S-d2. In fact, after taking the smaller-weight representative of each complementary subset pair, the first two nonempty subset weights are x1 and x2. Sorting the lower and upper endpoints of the occupied noncentral boxes separately gives a closed hull for each of these order statistics, and subtracting the hulls from S bounds d1 and d2.

Flipping the two smallest weights acts freely in four-element orbits on the complementary sign-pattern pairs. The four absolute magnitudes in an orbit are distinct by separation. For any chosen occupied slot in an orbit, take a global choice of signs that makes its signed magnitude positive. The four signed representatives then have the form

    c, c+s*d1, c+t*d2, c+s*d1+t*d2

where s,t are in {-1,1}. Thus every occupied slot must have three distinct partners. Each of the other three boxes can be used with either sign. For fixed signed boxes and slopes, eliminate c by requiring every shifted lower endpoint to be at most every shifted upper endpoint. The resulting 16 closed linear inequalities in d1,d2 are checked inside their hulls with d1 <= d2. This is a necessary local test: different slots can still choose different deltas and witness squares.

The replay checks each surviving candidate square by both rational polygon clipping and independent exact vertex enumeration. On the four already pinned occupancies it finds respectively 3, 6, 15 and 5 slots without square support. In those four occupancies the unsupported slots have no candidate after the initial signed-edge filters, and the exact polygon checks audit the supported slots. All four occupancies were previously excluded by first-flip matching. A separate 32-slot synthetic example has perfect matchings at both forced deltas (3 and 5), yet slot 102 has no square support. This distinguishes the signed-square test from imposing both matchings independently. The actual six powers of two supply a positive control. No full duty is excluded. The established interval for the optimum remains 149-161.

## Reproduce

Use the pinned singleton-sieve archive and its exact prepare command in the [prior replay](../singleton-tail-sieve/README.md). Run the archive preparation under POSIX line endings so the reconstructed model matches the pinned SHA-256. The square replay reads the previous vectors and audit and checks their pinned hashes. It can use the pinned Git blob bytes if checkout line endings differ.

    sha256sum -c SHA256SUMS
    python3 replay.py /path/to/extracted-singleton-sieve

To audit the next saved occupancy:

    python3 replay.py /path/to/extracted-singleton-sieve --candidate /path/to/result.json

An exact next model can add a support row for each occupied slot conditional on the two selected top-magnitude modes and use the enumerated squares as support. It would still have to close all other modes and duties before certifying a larger lower bound.
