#!/usr/bin/env python3
# Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
"""Independent recurrence and direct symplectic checks in the smallest spaces."""
from itertools import combinations_with_replacement, product


def recurrence(t):
    s = 4**t - 3**t
    yield s
    for m in range(t, 0, -1):
        s = (s*s + (2**m - 2)*s) // (4*(4**m-1))
        yield s


def scan():
    winners = []
    for t in range(1, 201):
        for k, s in enumerate(recurrence(t)):
            n = t - k
            if n > 0:
                assert (1 << k)*(4**n-s) <= 3**t
            if n <= t < 2*n and s == 0:
                winners.append((n, t))
    assert min(winners) == (37, 73)
    assert all(x in winners for x in ((52, 100), (109, 200)))
    assert list(recurrence(71))[35] == 40
    print('recurrence through t=200: first (37,73), penultimate odd frontier 40')


def direct(k):
    # Enumerate actual ordered X,Z column forms up to a permutation of sites.
    # No basis reduction. Offsets are not used: try every local Pauli y.
    d = 1 << k
    all_forms = list(product(range(d), repeat=2))
    parity = lambda x: bin(x).count('1') % 2
    events = {}
    for a, b in all_forms:
        events[a, b] = []
        for x, z in product(range(2), repeat=2):
            bad = sum(1 << r for r in range(d)
                      if (x ^ parity(a & r), z ^ parity(b & r)) == (0, 1))
            events[a, b].append(((a*z) ^ (b*x), bad))
    count = 0
    for word in combinations_with_replacement(all_forms[1:], 2*k+1):
        if any(all(not parity(a & r) and not parity(b & r) for a, b in word)
               for r in range(1, d)):
            continue
        if any(sum(((a >> i) & (b >> j) & 1) ^ ((a >> j) & (b >> i) & 1)
                   for a, b in word) % 2 for i in range(k) for j in range(i)):
            continue
        count += 1
        states = {(0, 0)}
        for site in word:
            states = {(s ^ v, u | w) for s, u in states for v, w in events[site]}
        if (0, (1 << d)-1) not in states:
            raise ValueError(word)
    print(f'direct Pauli check k={k}: {count} full-rank isotropic multisets')


def boxes(n):
    # Letters 0,1,2 denote I,X,Y. The four rows are an explicit one-bit
    # isometry; the logical symbols 0,1,2,3 denote I,X,Z,Y respectively.
    single = [(0, 0), (1, 0), (2, 1), (2, 2)]
    words = {x: sum((single[j] for j in x), ()) for x in product(range(4), repeat=n)}

    def pairing(x, y):
        return sum(a != 0 and b != 0 and a != b for a, b in zip(x, y)) % 2

    assert all(pairing(x, y) == pairing(f, g)
               for x, f in words.items() for y, g in words.items())
    total = maximum = 0
    for deletion in product(range(3), repeat=2*n):
        labels = [x for x, w in words.items() if all(a != b for a, b in zip(w, deletion))]
        total += len(labels)
        maximum = max(maximum, len(labels))
        if labels:
            translated = [tuple(a ^ b for a, b in zip(x, labels[0])) for x in labels]
            assert not any(pairing(x, y) for x in translated for y in translated)
    assert maximum <= 2**n and total == 4**n * 2**(2*n)
    print(f'box check n={n}: incidences={total}, maximum={maximum}')


if __name__ == '__main__':
    for dimension in (1, 2, 3):
        boxes(dimension)
    scan()
    direct(1)
    direct(2)
