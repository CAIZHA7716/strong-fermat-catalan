"""Reproduce the ancillary computations in the conditional Fermat-Catalan paper.

Python 3.10+, standard library only. Run from the archive root. Nothing here
constructs a geometric comparison, proves an external parametrization, or
checks the Lean proofs. By default all finite searches, including the larger
Edwards search, are run. The optional --quick run omits that search.
"""
import argparse
from fractions import Fraction as Q
import json
from math import gcd
import os
from pathlib import Path
from runpy import run_path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required. Do not use -O or PYTHONOPTIMIZE.")


def from_json(name):
    return json.loads((BASE / name).read_text(encoding="utf8"))


def examples():
    values = [
        (1, 7, 2, 3, 3, 2), (2, 5, 7, 2, 3, 4), (7, 3, 13, 2, 2, 9),
        (2, 7, 17, 3, 71, 2), (3, 5, 11, 4, 122, 2),
        (33, 8, 1549034, 2, 15613, 3), (1414, 3, 2213459, 2, 65, 7),
        (9262, 3, 15312283, 2, 113, 7), (17, 7, 76271, 3, 21063928, 2),
        (43, 8, 96222, 3, 30042907, 2)]
    triples = set()
    for a, i, b, j, c, k in values:
        x, y, z = a**i, b**j, c**k
        assert 0 < x and 0 < y and x+y == z and gcd(x, y) == 1
        assert min(i, j, k) >= 2 and i*j+j*k+i*k < i*j*k
        triples.add((min(x, y), max(x, y), z))
    assert len(triples) == 10
    assert 3**4 * 11**3 + 5**8 == 706**2
    assert gcd(3**4 * 11**3, 5**8) == 1
    assert 8**4 * 70**2 * 30 < 2**30
    residues = {t*t % 32 for t in range(32)}
    assert residues == {0, 1, 4, 9, 16, 17, 25}
    assert not any((-p*q) % 32 in residues and
                   (-p*p-50*p*q-125*q*q) % 32 in residues
                   for p in range(32) for q in range(32) if p % 2 or q % 2)
    print("Ten witnesses, mixed example, and mod-32 test passed.")


def comparisons():
    data = run_path(str(BASE / "campana-check.py"))
    ln, gain = data["ln"], data["gain"]
    for c, w, a, z, b in [
        (Q(5, 2), "1.104", ".650", ".761", ".271"),
        (Q(3), "1.463", ".8375", ".963", ".3458"),
        (Q(7, 2), "1.735", "1.020", "1.163", ".417"),
        (Q(5), "2.534", "1.543", "1.758", ".625"),
        (Q(7), "3.583", "2.216", "2.549", ".897")]:
        assert gain(c, c-1, Q(w), False) > Q(a)
        assert gain(c, c-1, Q(z), True) > Q(b)
    for key, gap, slope, bound, exp in [
        ("bb5", ".366", 1018, 16251, 2782), ("cc5", ".05", 67, 6177, 1341),
        ("dd5", ".105", 24*13, 24593, 2972), ("bb", ".366", 1018, 21607, 2782),
        ("cc", ".027", 67, 19758, 2482), ("dd", ".231", 24*13, 12891, 1351)]:
        assert data[key] < bound * ln(2)[0], key
        assert Q(slope) / Q(gap) < exp <= 3072
        assert bound < 32767
    assert Q(".048") * 288 * ln(2)[0] > Q(289, 24)*ln(2)[1]+Q("1.022")
    # At an exempt prime m=3 does not meet the fourth-order branch.
    # The full zero-weight charge and all missed gains fit the old allowance.
    assert 342 == 2*3**2*19 and 342 + 1 == 7**3
    assert (1-6+25) % 7 != 0 and 256 % 7 != 0
    for nu, marks, k in [(5, 360, 4), (7, 480, 3)]:
        assert k <= 4
        for m in range(4):
            loss = marks*Q(8,19)*data["cap"](4*marks, 5)+2*Q("1.183")*m
            assert loss < 1018
    # The upper bounds used in the two remaining sum cases and trace boxes.
    lo, hi = ln(2)
    assert (Q(".13194")-Q(1,8))*92*lo > Q(5,4)*hi-Q(".42605")
    assert (Q(".13092")+Q(".05329")-Q(1,6))*50*lo > (
        (Q(1,4)+Q(7,78))*ln(3)[1]+(Q(2,3)+Q(1,39))*hi-Q(".256040"))
    for extra, bits in [(Q(1,48*17),258), (Q(0),221)]:
        assert (Q(".050048")-Q(1,24)-extra)*bits*lo > Q("1.27953")
    assert (Q(".17730")-Q(1,6))*88*lo > Q(".46645")+Q(".17730")*hi
    for n, g, bits in [(4,1,67),(4,2,51),(5,1,73),(5,2,65)]:
        k = Q(1,3)+Q(".10009") if g == 1 else (Q(1,6) if n==4 else Q(7,24))
        assert (Q(".10009")-Q(1,12))*bits*lo > (
            Q(".368")+ln(3)[1]*Q(14,36)-Q(".31891")+k*hi
            + (0 if n==4 else Q(".10009")*hi))
    print("Small-exponent and exceptional-prime comparisons passed.")
    for x, nu in ((Q(-25, 3), 5), (Q(-98, 13), 7)):
        if nu == 5:
            p, q, d, h, k = x*x+6*x+25, x+1, 256, Q(25, 16), 4
        else:
            p, q, d, h, k = x*x+13*x+49, x*x+5*x+1, 1728, Q(196, 27), 3
        j = p*q**k/(d*x)
        assert h*p == x*x and j not in (0, 1)
        assert max(abs(j.numerator), j.denominator) < 2**100
    print("Rational comparisons in the tables and exceptional heights passed.")


def fifths():
    m = run_path(str(BASE / "equal-fifths.py"))
    result = m["run"]()
    assert json.loads(json.dumps(result)) == from_json("equal-fifths.json")
    # Independent comparison with nP for P=(1,4) on y^2=x^3+10x^2+5x.
    # We use the tangent at P for 2P and the chord with P thereafter.
    # Equality of the finite lists checks the enumeration. It does not by
    # itself prove that no further rational points occur at bounded height.
    for bits, want in m["stages"](13112):
        x, y = Q(1), Q(4)
        seen = {x}
        for n in range(2, len(want)+1):
            slope = Q(7, 2) if n == 2 else (y-4)/(x-1)
            x = slope*slope-11-x
            y = -4-slope*(x-1)
            assert y*y == x*(x*x+10*x+5)
            if n == 2:
                assert (x, y) == (Q(1, 4), Q(-11, 8))
            seen.add(x)
        assert seen == want
        print("Coordinate comparison at", bits, "bits:", len(seen), "matched")


def edwards(quick):
    import check_powerful_fifth
    d = check_powerful_fifth.run()
    assert json.loads(json.dumps(d)) == from_json("powerful-fifth.json")
    print("Bounded powerful-base check", d["summary"], flush=True)
    for options in ([["--test"]] if quick else [["--test"], []]):
        subprocess.run([sys.executable, "-B", "-X", "utf8", "sixty-edwards.py",
                        *options], cwd=BASE, check=True)
    if quick:
        print("Quick check only. Full search at 768 bits omitted.")
    else:
        assert from_json("sixty-edwards.json")["parameters"] == dict(
            bound=8192, bits=768, families=27, grid=3623657472,
            intervals=926, survivors=413, squares=23, triples=[[3,-2,1]])
        print("Full Edwards replay matched the recorded per-row data.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    os.chdir(BASE)
    examples()
    comparisons()
    fifths()
    edwards(args.quick)
