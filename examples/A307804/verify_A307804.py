# SPDX-License-Identifier: Apache-2.0
"""Exact checks for OEIS A307804. Python 3.8+, standard library only.

python verify_A307804.py
python verify_A307804.py path/to/b307804.txt

The optional OEIS table is used only for comparison after every value is computed.
"""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys


def check(left, right, label):
    if left != right:
        raise ArithmeticError(f"{label}: {left} != {right}")


def enumerate_graphs(n):
    """All rows choose two endpoints with repetition. Each matrix occurs once."""
    counts = [0] * (n + 1)
    capacity = [2] * n
    pairs = list(combinations_with_replacement(range(n), 2))

    def visit(i, parts):
        if i == n:
            counts[len(set(parts))] += 1
            return
        for a, b in pairs:
            if not capacity[a] or capacity[b] <= int(a == b):
                continue
            capacity[a] -= 1
            capacity[b] -= 1
            # Weak connectivity: add edges i--a and i--b without directions.
            joined = (parts[i], parts[a], parts[b])
            visit(i + 1, tuple(parts[i] if p in joined else p for p in parts))
            capacity[a] += 1
            capacity[b] += 1

    visit(0, tuple(range(n)))
    return counts


def triangle(N):
    # In the row/column bipartite graph, components are alternating cycles
    # or a doubled edge. Sum all[n] x^n/(n!)^2 = exp(x/2)/sqrt(1-x).
    total = [1, 1]
    for n in range(2, N + 1):
        total.append(n*n*total[-1] - n*(n-1)**2//2*total[-2])
    b = [0]
    T = [[1]]
    for n in range(1, N + 1):
        # Remove the original digraph component containing the first label.
        b.append(total[n] - sum(comb(n-1, i-1)*b[i]*total[n-i]
                                for i in range(1, n)))
        row = [0]*(n+1)
        for i in range(1, n+1):
            w = comb(n-1, i-1)*b[i]
            for k, t in enumerate(T[n-i], 1):
                row[k] += w*t
        check(sum(row), total[n], ("row sum", n))
        check(row[n], 1, ("diagonal", n))
        T.append(row)
    return T, b


def verify(T, b):
    N = len(T)-1
    c, d = [0], [1]
    for n in range(1, N):
        c.append(n*b[n+1] - sum(comb(n+1, i+1)*b[n-i+1]*c[i]
                                 for i in range(1, n)))
        # Compare coefficients in D(F)=F'. T(n,n)=1 makes this triangular.
        d.append(b[n+1] - sum(T[n][i]*d[i] for i in range(n)))
    for n in range(1, N+1):
        for k in range(1, n):
            rhs = sum(comb(n, j)*c[j-1]*T[n-j+1][k] for j in range(2, n-k+2))
            check((n-k)*T[n][k], rhs, ("column", n, k))
    for n in range(N):
        for k in range(n+1):
            rhs = sum(T[n][j]*comb(j, k)*d[j-k] for j in range(k, n+1))
            check(T[n+1][k+1], rhs, ("production", n, k))
    for n in range(2, N + 1):
        check(T[n][n-1], 2*comb(n, 2), ("first subdiagonal", n))
    for n in range(3, N + 1):
        check(T[n][n-2], 14*comb(n, 3) + 12*comb(n, 4), ("second subdiagonal", n))
    print("c[1:5] =", c[1:5], " d[0:5] =", d[:5])
    print("Column identities:", N*(N-1)//2, " production identities:", N*(N+1)//2)


def compare(T, filename):
    entries = []
    for line in Path(filename).read_text(encoding="utf-8-sig").splitlines():
        line = line.partition("#")[0].strip()
        if line:
            i, value = map(int, line.split())
            check(i, len(entries), "OEIS index")
            entries.append(value)
    flat = [x for row in T for x in row]
    check(len(entries), len(flat), "OEIS data length")
    for i, (value, actual) in enumerate(zip(entries, flat)):
        check(actual, value, ("OEIS", i))
    print("OEIS entries matched:", len(entries))


if __name__ == "__main__":
    table, weights = triangle(140)
    for n in range(7):
        row = enumerate_graphs(n)
        check(row, table[n], ("direct enumeration", n))
        print(f"n={n}  {row}  total={sum(row)}")
    verify(table, weights)
    if len(sys.argv) == 2:
        compare(table, sys.argv[1])
    print("All requested checks passed.")
