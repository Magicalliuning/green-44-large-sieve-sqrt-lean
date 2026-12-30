# Large Sieve Bound for 1000 Primes Below sqrt(N) (Green Problem 44)

Pure-Mathlib Lean 4 formalization of `Green44.green_44.variants.less_than_sqrt` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/44.lean).

## Overview

Unconditional pure-Mathlib Lean 4 formalization of Green44.green_44.variants.less_than_sqrt: sifting [1, N] by floor(p_i/2) residue classes for 1000 distinct primes p_0 < ... < p_999 < sqrt(N) leaves at most N/10 integers.

## Proof Summary

Zero-calculus finite-sum large sieve combining discrete Parseval variance per prime with Cauchy-Schwarz duality, the Fejer kernel majorant on [1, N], Schur's test, and Real.mul_le_sin, establishing the sharper bound 100 * |remaining| <= N.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`

```bash
lake build
./scripts/verify-comparator.sh
```
