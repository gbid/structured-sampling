"""Enumerate uniformly shuffled tickets as an independent finite oracle check."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def check_box(anchor, caps, weights):
    tickets = [(-1, k) for k in range(anchor)]
    tickets += [(i, k) for i, cap in enumerate(caps) for k in range(cap)]
    outputs, queries = Counter(), Counter()
    for order in permutations(tickets):
        seen = set()
        for i, k in order:
            if i != -1:
                seen.add(i)
            if i == -1 or k < weights[i]:
                outputs[i] += 1
                queries.update(seen)
                break
    count = factorial(len(tickets))
    total = anchor + sum(weights)
    assert Fraction(outputs[-1], count) == Fraction(anchor, total)
    for i, cap in enumerate(caps):
        assert Fraction(outputs[i], count) == Fraction(weights[i], total)
        assert Fraction(queries[i], count) == Fraction(cap, total - weights[i] + cap)


def check_sparse(n, r, guess):
    outcomes = range(n + 1)
    for world in outcomes:
        law = [(1 - r) * (j == 0) + r * (j == world) for j in outcomes]
        mix = [(1 - r) * (j == 0) + r * (1 - guess) * (j == world)
               + r * guess / (n + 1) for j in outcomes]
        error = sum(abs(p - q) for p, q in zip(law, mix)) / 2
        queries = n * r * (1 - guess)
        assert error == r * guess * n / (n + 1)
        assert queries == n * r - (n + 1) * error


if __name__ == '__main__':
    cases = 0
    for anchor, caps in [(1, (1, 2, 2)), (2, (0, 1, 2)), (1, (2, 1, 1, 1))]:
        for weights in product(*(range(cap + 1) for cap in caps)):
            check_box(anchor, caps, weights)
            cases += 1
    print(f'{cases} capped-star vectors passed exact permutation enumeration.')
    for n, r, guess in product(range(1, 7), (Fraction(1, 4), Fraction(2, 3)),
                               (Fraction(0), Fraction(1, 5), Fraction(1))):
        check_sparse(n, r, guess)
    print('36 sparse-star mixtures passed exact TV and cost checks.')
