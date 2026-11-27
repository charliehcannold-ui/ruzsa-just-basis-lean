# A formal proof of Ruzsa's just-basis theorem (Erdős #1192, r = 2)

This repository contains a complete Lean 4 + Mathlib proof of

```lean
theorem Erdos1192.ruzsa :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))
```

where `f_r A r n` counts the ordered `r`-tuples from `A` summing to `n`. In words: there is a basis
of order 2 of ℕ whose representation function is bounded in mean square. This is Ruzsa's theorem
(I. Z. Ruzsa, *A just basis*, Monatsh. Math. 109 (1990), 145–151), the `r = 2` case of
[Erdős Problem #1192](https://www.erdosproblems.com/1192).

The statement and the definition of `f_r` are copied verbatim from
`erdos_1192.variants.ruzsa` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1192.lean).

```
#print axioms Erdos1192.ruzsa
'Erdos1192.ruzsa' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no `sorry`s and no `native_decide`.

## Proof outline

The proof does not follow Ruzsa's original argument.

1. **Finite construction** (`Erdos1192/Ruzsa.lean`). For a prime `p ≥ 5`, choose a quadratic
   non-residue `ν` with `2ν ≠ 1`, set `c = 2ν − 1`, and take three parabolas in `(ZMod p)²`:

   `A_p = {(x, x²)} ∪ {(x, −x²)} ∪ {(x, c·x²)}`.

   - *Coverage* (`isGBasis_three`): every `(s, t)` is a sum of two points of `A_p`. For `s ≠ 0`,
     `(x, x²) + (y, −y²)` gives a linear equation. For `s = 0`, use `(x,x²) + (−x,x²)` when `t/2`
     is a square, and `(−y, cy²) + (y, y²)` (because `c + 1 = 2ν`) when it is not.
   - *Energy* (`gEnergy_three_le`): `E₂(A_p) ≤ 333 p²`. Each nonzero target has at most 18
     representations, because each pair of parabolas meets it in a nonzero polynomial of degree
     ≤ 2, and `0` has at most `|A_p| ≤ 3p`.
2. **Lift from `(ZMod p)^d` to `ℤ_M`** (`Gadget.lean`). Points are written in base `2p` with
   one carry bit per digit, and the energy grows by at most a constant factor.
3. **Lift from cyclic groups to ℕ** (`Lift.lean`, `LiftFp.lean`). One block per scale, with
   primes chosen by Bertrand's postulate. Blocks at different scales are glued by a Minkowski
   inequality for `r`-fold energies (`Minkowski.lean`), proved via the discrete Fourier transform
   on `ZMod N`.

`Descent.lean` also proves the converse direction: for each `r`, Erdős #1192 at order `r` is
*equivalent* to the existence of bases of all cyclic groups `ℤ_m` with `r`-fold energy
`≤ C·m` (`erdos_at_iff_zmod`).

## Build

Lean `v4.36.0`, Mathlib `v4.36.0`.

```bash
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

## Authorship and AI use

This proof was produced with substantial AI assistance, directed by
[@charliehcannold-ui](https://github.com/charliehcannold-ui).

- The lifting machinery (`Energy`, `Minkowski`, `Lift`, `Descent`, `Digits`, `Gadget`,
  `LiftFp`) was written by AI agents (Anthropic's Claude) from a written blueprint.
- The three-parabola construction and `Ruzsa.lean` were found and written by Claude.

Every human-readable argument was reviewed, and the whole development is checked by Lean's
kernel. Correctness rests on the Lean check; the statement is the formal-conjectures one.

## License

Apache 2.0 (see `LICENSE`). `Erdos1192/Statement.lean` contains material from
google-deepmind/formal-conjectures (© The Formal Conjectures Authors, Apache 2.0), modified as
noted in that file.
