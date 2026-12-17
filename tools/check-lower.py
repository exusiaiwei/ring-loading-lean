#!/usr/bin/env python3
"""Independent short check of the known lower example. No Lean dependency."""

from itertools import product

block = ((4, 4), (5, 11), (12, 2), (8, 8), (2, 12), (11, 5))
rows = block + block
cap = max(u + v for u, v in rows)


def one_block(start):
    reachable = {start}
    for u, v in block:
        reachable = {y for x in reachable for y in (x - u, x + v) if abs(y) < 9}
    return reachable


def discrepancy(word):
    current = -sum(word)
    peak = abs(current)
    for step in word:
        current += 2 * step
        peak = max(peak, abs(current))
    return peak


def main():
    transfer = {s: one_block(s) for s in range(-8, 9)}
    assert all(transfer[-s] == {-t for t in ends} for s, ends in transfer.items())
    print("start, after one block, after two blocks")
    for s, ends in transfer.items():
        twice = set().union(*(transfer[t] for t in ends))
        assert -s not in twice
        if s >= 0:
            print(s, sorted(ends), sorted(twice))
    words = product(*[(-u, v) for u, v in rows])
    peak, word = min((discrepancy(z), z) for z in words)
    assert (peak, cap) == (18, 16)
    print(f"optimal discrepancy {peak}/{cap} from {word}")


if __name__ == "__main__":
    main()
