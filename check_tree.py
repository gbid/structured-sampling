"""Exact finite-state evaluation of cached rejection on full ternary trees."""
from fractions import Fraction
from functools import cache
from itertools import product

ALPHABET = 'ab#'


def terminal_law(rows, horizon):
    result = {}
    for letters in product(rows[''], repeat=horizon):
        word = ''.join(letters)
        probability = Fraction(1)
        for k, token in enumerate(word):
            probability *= rows[word[:k]][token]
        result[word] = probability
    return result


def conditional(law, markers):
    total = sum(p for word, p in law.items() if any(t in word for t in markers))
    return {word: p / total if any(t in word for t in markers) else 0 for word, p in law.items()}


def evaluate(horizon, alphabet=ALPHABET, markers='#', allow_zeros=False):
    prefixes = [''.join(p) for k in range(horizon) for p in product(alphabet, repeat=k)]
    rows = {}
    for j, prefix in enumerate(prefixes):
        weights = [1 + (j + i * (j + 1)) % 5 for i in range(len(alphabet))]
        if allow_zeros:
            weights[j % len(alphabet)] = 0
        rows[prefix] = {a: Fraction(w, sum(weights)) for a, w in zip(alphabet, weights)}
    law = terminal_law(rows, horizon)
    assert sum(law.values()) == 1
    visited = {word: frozenset(word[:k] for k in range(horizon)) for word in law}

    @cache
    def remaining(seen):
        # A failed proposal which does not enlarge the cache is a self-loop.
        self_loop = future = Fraction(0)
        new_reads = sum(p * len(visited[word] - seen) for word, p in law.items())
        for word, p in law.items():
            if p and all(t not in word for t in markers):
                more = seen | visited[word]
                if more == seen:
                    self_loop += p
                else:
                    future += p * remaining(more)
        return (new_reads + future) / (1 - self_loop)

    baseline_cost = remaining(frozenset())
    predicted = Fraction(0)
    for prefix in prefixes:
        reach = sum(p for word, p in law.items() if word.startswith(prefix))
        outside = sum(p for word, p in law.items() if any(t in word for t in markers) and not word.startswith(prefix))
        cost = reach / (reach + outside)
        forced = []
        for symbol in (markers[0], markers[1] if len(markers) > 1 else 'a'):
            changed = rows | {prefix: {a: int(a == symbol) for a in alphabet}}
            forced.append(conditional(terminal_law(changed, horizon), markers))
        tv = sum(abs(forced[0][word] - forced[1][word]) for word in law) / 2
        assert tv == cost
        predicted += cost
    assert baseline_cost == predicted
    return len(prefixes), remaining.cache_info().currsize, baseline_cost


if __name__ == '__main__':
    for horizon, alphabet, markers, zeros in [(2, 'ab#', '#', False), (3, 'ab#', '#', False),
                                             (3, 'ab#!', '#!', True)]:
        nrows, states, expected = evaluate(horizon, alphabet, markers, zeros)
        print(f'Horizon {horizon}, alphabet {alphabet}: {nrows} row bounds, {states} reachable caches, '
              f'exact expected cost {expected} ({float(expected):.6f}).')
