#!/usr/bin/env python3
# Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
"""Complement of the three-column reserve test: intersecting planes in F2^5."""
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor


def rank(vectors):
    span = {0}
    for x in vectors:
        span |= {x ^ y for y in span}
    return len(span).bit_length() - 1


def check_three():
    # In three dimensions each plane of linear forms has a one-dimensional
    # annihilator. Its tiles are the four pairs with that direction.
    pairs = {v: [((1 << x) | (1 << (x ^ v))) for x in range(8) if x < (x ^ v)]
             for v in range(1, 8)}
    count = 0
    for directions in combinations_with_replacement(pairs, 5):
        if not any(a | b | c | d | e == 255 for a, b, c, d, e in
                   product(*(pairs[v] for v in directions))):
            raise ValueError(directions)
        count += 1
    print(f'dimension-three residuals={count}')


@lru_cache(None)
def split(v):
    """Can two disjoint dependent subfamilies cover the two halves?"""
    if 0 in v:
        # One projected plane can cover a whole half. Five other forms in
        # dimension at most four are dependent, covering the other half.
        return True
    for size in range(2, len(v)//2 + 1):
        for group in combinations(range(len(v)), size):
            if reduce(xor, (v[j] for j in group)) == 0:
                if rank(v[j] for j in range(len(v)) if j not in group) < len(v)-size:
                    return True
    return False


def check_pencil(r, m):
    # Quotient by the common line. Select a basis from the planes and
    # normalize it; the XOR of all quotient vectors is zero by isotropy.
    basis = tuple(1 << j for j in range(r))
    tested = changes = 0
    for row in combinations_with_replacement(range(1, 1 << r), m):
        if reduce(xor, row) != (1 << r)-1:
            continue
        tested += 1
        if split(row):
            continue
        changes += 1
        # When r=4 and six planes remain, the seventh column is a line.
        # Activate it and work on the complementary affine hyperplane. If
        # it is the common line, six hyperplanes there suffice. Otherwise
        # quotient by each possible nonzero image h of the line.
        for h in range(1, 16) if m == 6 and r == 4 else [0]:
            vectors = basis + row
            for reserve in combinations(range(r + m), r):
                if rank(vectors[j] for j in reserve) != r:
                    continue
                left = tuple(sorted(min(x, x ^ h) for j, x in enumerate(vectors)
                                    if j not in reserve))
                if split(left):
                    break
            else:
                raise ValueError((r, m, row, h))
    print(f'pencil rank={r} residual planes={m} tested={tested} refined={changes}')


if __name__ == '__main__':
    check_three()
    for m in (6, 7):
        for r in range(1, 5):
            check_pencil(r, m)
