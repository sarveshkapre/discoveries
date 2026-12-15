"""Check the order-five quotient census with exact rational arithmetic."""
from fractions import Fraction
from itertools import combinations, permutations


def unlabeled_graphs(n):
    edges = list(combinations(range(n), 2))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    relabelings = [
        [edge_index[tuple(sorted((perm[i], perm[j])))] for i, j in edges]
        for perm in permutations(range(n))
    ]
    seen = set()
    for value in range(1 << len(edges)):
        if value in seen:
            continue
        active = [i for i in range(len(edges)) if value >> i & 1]
        for mapping in relabelings:
            seen.add(sum(1 << mapping[i] for i in active))
        yield [edges[i] for i in active]
    assert len(seen) == 1 << len(edges)


def maximal_independent_sets(n, edges):
    independent = {
        support for support in range(1 << n)
        if all(not (support >> i & 1 and support >> j & 1) for i, j in edges)
    }
    return sorted(
        support for support in independent
        if all(support >> i & 1 or support | (1 << i) not in independent for i in range(n))
    )


def solve_active(rows, n):
    matrix = [[Fraction(y) for y in row] for row in rows]
    for column in range(n):
        pivot = next((i for i in range(column, n) if matrix[i][column]), None)
        if pivot is None:
            return None
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        value = matrix[column][column]
        matrix[column] = [y / value for y in matrix[column]]
        for i in range(n):
            factor = matrix[i][column]
            if i != column and factor:
                matrix[i] = [y - factor * z for y, z in zip(matrix[i], matrix[column])]
    return tuple(row[-1] for row in matrix)


def vertices(n, supports, extra=()):
    # Every vertex has n independent active inequalities, even when
    # some coordinates are forced to equal one by singleton hyperedges.
    inequalities = []
    for i in range(n):
        coordinate = tuple(int(i == j) for j in range(n))
        inequalities.extend([(*coordinate, 0), (*(-x for x in coordinate), -1)])
    for support in supports:
        inequalities.append((*(support >> i & 1 for i in range(n)), 1))
    inequalities.extend(extra)
    result = set()
    for rows in combinations(inequalities, n):
        point = solve_active(rows, n)
        if point is not None and point not in result and all(
            sum(coefficient * x for coefficient, x in zip(row, point)) >= row[-1]
            for row in inequalities
        ):
            result.add(point)
    assert result
    return result


def main():
    counts = []
    exceptions = []
    for n in range(1, 6):
        count = 0
        for graph in unlabeled_graphs(n):
            count += 1
            supports = maximal_independent_sets(n, graph)
            found = vertices(n, supports)
            fractions = {v for v in found if any(x.denominator != 1 for x in v)}
            if fractions:
                assert n == 5 and len(graph) == 5
                assert all(sum(i in e for e in graph) == 2 for i in range(n))
                assert fractions == {(Fraction(1, 2),) * 5}
                assert len(found - fractions) == 11
                tightened = vertices(n, supports, [(1, 1, 1, 1, 1, 3)])
                assert tightened == found - fractions
                exceptions.append(n)
        counts.append(count)
    assert counts == [1, 2, 4, 11, 34]
    assert exceptions == [5]
    print("Unlabeled graph counts by order:", counts)
    print("Fractional exception: C5, all-half vector only.")
    print("Adding sum(x) >= 3 leaves exactly its 11 integral covers.")


if __name__ == "__main__":
    main()
