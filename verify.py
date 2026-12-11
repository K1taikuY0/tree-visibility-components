"""Compare the recurrence with direct slide enumeration on unlabeled trees."""

import argparse
from collections import Counter
from itertools import combinations

from count_components import component_polynomial


def rooted_form(adj, node, parent=-1):
    children = [rooted_form(adj, child, node) for child in adj[node] if child != parent]
    return "(" + "".join(sorted(children)) + ")"


def trees_by_order(limit):
    """Grow each unlabeled tree by attaching a leaf, then deduplicate."""
    current = [[[]]]
    for order in range(1, limit + 1):
        yield order, current
        if order == limit:
            break
        new = {}
        for adj in current:
            for vertex in range(order):
                grown = [neighbors.copy() for neighbors in adj] + [[vertex]]
                grown[vertex].append(order)
                key = min(rooted_form(grown, root) for root in range(order + 1))
                new.setdefault(key, grown)
        current = list(new.values())


def direct_counts(adj):
    n = len(adj)
    interiors = [[0] * n for _ in adj]
    for source in range(n):
        queue = [(source, -1, 0)]
        for u, parent, used in queue:
            interiors[source][u] = used & ~(1 << source)
            for v in adj[u]:
                if v != parent:
                    queue.append((v, u, used | (1 << u)))

    feasible = set()
    for mask in range(1 << n):
        cells = [u for u in range(n) if mask >> u & 1]
        if all(not (interiors[x][y] & mask) for x, y in combinations(cells, 2)):
            feasible.add(mask)

    result = Counter()
    while feasible:
        first = feasible.pop()
        result[first.bit_count()] += 1
        queue = [first]
        for current in queue:
            for x in range(n):
                if current >> x & 1:
                    for y in adj[x]:
                        if not (current >> y & 1):
                            following = current ^ (1 << x) ^ (1 << y)
                            if following in feasible:
                                feasible.remove(following)
                                queue.append(following)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-order", type=int, default=10)
    args = parser.parse_args()
    if args.max_order < 1:
        parser.error("--max-order must be positive")

    total = 0
    for order, trees in trees_by_order(args.max_order):
        for adj in trees:
            actual = direct_counts(adj)
            formula = component_polynomial(adj)
            assert actual == formula, (adj, actual, formula)
        total += len(trees)
        print(f"Order {order}: verified {len(trees)} trees.", flush=True)
    print(f"Total: {total} trees.")


if __name__ == "__main__":
    main()
