"""Count token-sliding components in mutual-visibility layers of a tree."""

from collections import Counter


def plus(*terms):
    total = Counter()
    for term in terms:
        total.update(term)
    return total


def multiply(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] += a * b
    return result


def child_choices(choices, cap):
    """Count subsets of children, with the last entry pooling counts >= cap."""
    terms = [Counter({0: 1})] + [Counter() for _ in range(cap)]
    for option in choices:
        updated = [term.copy() for term in terms]
        for size, term in enumerate(terms):
            updated[min(size + 1, cap)].update(multiply(term, option))
        terms = updated
    return terms


def component_polynomial(adj):
    """Return the layer counts of all sizes for a nonempty adjacency-list tree."""
    parent = [-2] * len(adj)
    parent[0] = -1
    order = [0]
    for v in order:
        for u in adj[v]:
            if parent[u] == -2:
                parent[u] = v
                order.append(u)

    leaf = Counter({1: 1})
    lines = [Counter() for _ in adj]
    branches = [Counter() for _ in adj]
    answer = Counter({0: 1, 1: 1})
    if len(adj) > 1:
        answer[2] = 1

    for v in reversed(order):
        children = [u for u in adj[v] if parent[u] == v]
        nonleaf = [plus(lines[u], branches[u]) for u in children]
        choices = child_choices([plus(leaf, term) for term in nonleaf], 3)
        lines[v] = plus(*nonleaf)
        branches[v] = plus(choices[2], choices[3])

        root_leaf = multiply(leaf, plus(*(branches[u] for u in children)))
        # For a root of degree two, choose exactly two nonleaf children.
        root_line = child_choices(nonleaf, 3)[2]
        answer.update(plus(root_leaf, root_line, choices[3]))
    return answer
