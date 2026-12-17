# OEIS A307804

[Lean proof](A307804.lean) · [Exact checks](verify_A307804.py) · [OEIS](https://oeis.org/A307804) · [Left to Solve](https://lefttosolve.com/p/oeis-a307804)

The Lean file needs only Mathlib. `A307804.kurkov` states both recurrences for rational component weights with `b 1 = 1` and their directed graph specialization.

## Additional results

- `productionCoeff_eq` proves that a triangular recursion computes the inverse Eulerian coefficients.
- `finite_production` uses these coefficients to give a row recurrence that requires no formal series reversion.
- `first_subdiagonal` and `second_subdiagonal` give the two diagonals next to the main diagonal for arbitrary normalized weights.
- `graph_second_subdiagonal` specializes the latter to the graph counts, expressed in terms of the connected counts for two and three vertices.

## Reproduce

In a Lean 4.33.1 project with Mathlib v4.33.1, run the following commands with the files in the current directory.

```sh
lake env lean A307804.lean
python verify_A307804.py
```

The Python script uses only the standard library (Python 3.8 or newer). It enumerates adjacency matrices through six vertices and checks the recurrences and the two subdiagonals through row 140. To compare all 10,011 entries with the [OEIS data](https://oeis.org/A307804/b307804.txt), pass the downloaded file as the argument `b307804.txt`.

## Attribution

This is a standalone adaptation and extension of the [statement by @NOELOO6](https://github.com/lefttosolve2/open-math-agents/pull/98115) and the [merged Lean proof by @weizj99](https://github.com/lefttosolve2/open-math-agents/blob/f99051763441cf3a3f8055c35cb935d51245c94c/proofs/oeis-a307804.lean). The original mathematical arguments are due to [Marco Mantovanelli](https://mathoverflow.net/a/510377) and [Tom Copeland](https://mathoverflow.net/a/490571). See the repository [license](../../LICENSE) and [notice](../../NOTICE).
