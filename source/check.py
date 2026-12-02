"""Independent bit-set check; requires only the Python 3 standard library."""
import argparse
from itertools import accumulate
from pathlib import Path
import re


def read_cores():
    """Read the literal gap lists that Lean itself uses."""
    result = {}
    pattern = r"def core(\d+) : List Nat := \[(.*?)\]\.flatten"
    for path in sorted((Path(__file__).parent / "Rulers" / "Certificates").glob("*.lean")):
        for q_text, chunk in re.findall(pattern, path.read_text(encoding="utf-8"), re.S):
            q = int(q_text)
            if q in result:
                raise ValueError(f"duplicate cutoff {q}")
            result[q] = list(map(int, re.findall(r"\d+", chunk)))
    if sorted(result) != list(range(3, 102)):
        raise ValueError("expected exactly cutoffs 3 through 101")
    return result


def positions(half, centre):
    return [0, *accumulate(half[::-1] + [2] * centre + half)]


def check_positions(xs):
    # Bit i is one exactly when i is a mark. A shift and intersection
    # count one ordered increasing pair for each possible left endpoint.
    bits = bytearray(xs[-1] // 8 + 1)
    for x in xs:
        bits[x // 8] |= 1 << (x % 8)
    mask = int.from_bytes(bits, "little")
    if mask.bit_count() != len(xs) or any(x + y != xs[-1] for x, y in zip(xs, reversed(xs))):
        raise ValueError("coordinates are not distinct and reflection-symmetric")
    for distance in range(1, len(xs)):
        multiplicity = (mask & (mask >> distance)).bit_count()
        if multiplicity >= distance:
            raise ValueError(f"distance {distance} occurs {multiplicity} times")
    # For distance >= len(xs), at most len(xs)-1 left endpoints can contribute.


def all_checks(cores):
    values = {}
    for q, core in sorted(cores.items()):
        slots = [d for d in range(3, q) for _ in range((d - 1) // 2)]
        if sorted(core) != slots:
            raise ValueError(f"incorrect gap multiset at cutoff {q}")
        tail = (q - 1) // 2
        for centre in (0, 1):
            xs = positions(core + [q] * tail, centre)
            check_positions(xs)
            for r in range(tail + 1):
                k = len(core) + r
                n = 2 * k + centre + 1
                diameter = 2 * (sum(slots) + r * q) + 2 * centre
                actual = xs[-1] - 2 * q * (tail - r)
                if actual != diameter or values.setdefault(n, diameter) != diameter:
                    raise ValueError(f"inconsistent profile at {n} marks")
    if sorted(values) != list(range(1, 5003)):
        raise ValueError("incomplete coverage")
    table = Path(__file__).with_name("diameters.txt")
    published = [tuple(map(int, row.split())) for row in table.read_text(encoding="utf-8").splitlines()
                 if row and not row.startswith("#")]
    if published != sorted(values.items()):
        raise ValueError("the accompanying diameter table disagrees with the certificates")
    print(f"99 half-words, 198 symmetric rulers, {len(values)} consecutive exact values.")
    for n in (1, 2, 3, 4, 5, 6, 7, 10, 100, 1000, 5001, 5002):
        print(f"S({n}) = {values[n]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--marks", type=int, metavar="N", help="print one optimal ruler, 1 <= N <= 5002")
    args = parser.parse_args()
    cores = read_cores()
    if args.marks is None:
        all_checks(cores)
        return
    n = args.marks
    if not 1 <= n <= 5002:
        parser.error("N must lie between 1 and 5002")
    k, centre = divmod(n - 1, 2)
    for q, core in sorted(cores.items()):
        r = k - len(core)
        if 0 <= r <= (q - 1) // 2:
            xs = positions(core + [q] * r, centre)
            check_positions(xs)
            print(" ".join(map(str, xs)))
            return
    raise ValueError("no certificate for requested size")


if __name__ == "__main__":
    main()
