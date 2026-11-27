module

public import Mathlib

@[expose] public section

/-!
# Challenge: Ruzsa's just-basis theorem (Erdős Problem #1192, case r = 2)

For `A ⊆ ℕ`, `f_r A r n` is the number of **ordered** `r`-tuples `(a_1, …, a_r) ∈ A^r` with
`a_1 + ⋯ + a_r = n`.

**Theorem (Ruzsa 1990).** There is a set `A ⊆ ℕ` such that
1. every sufficiently large `n` is a sum of two elements of `A` (`A` is an asymptotic basis of
   order 2), and
2. `∑_{n ≤ x} f_2(n)² = O(x)`, so the representation function is bounded in mean square.

Reference: I. Z. Ruzsa, *A just basis*, Monatsh. Math. 109 (1990), 145–151. Erdős asked
whether such a basis exists for every order `r ≥ 2` (Erdős Problem #1192, open for `r ≥ 3`).

The definition of `f_r` and the statement below are copied verbatim from
`erdos_1192.variants.ruzsa` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1192.lean`, Apache-2.0). Only the theorem's name differs.

Two remarks on the statement: `f_r` counts ordered tuples, so `f_2(n)` counts both `a + b` and
`b + a`; and `0 ∈ A` is allowed. Neither affects the mathematics, because a set satisfying the
theorem can be shifted away from `0`, and ordered counts are within a factor 2 of unordered ones.
-/

open Nat Filter Finset Set
open scoped Asymptotics BigOperators

namespace Erdos1192

/--
For $A\subset \mathbb{N}$ let $f_r(n)$ count the number of solutions to $n=a_1+\cdots+a_r$
with $a_i\in A$.
-/
noncomputable def f_r (A : Set ℕ) (r n : ℕ) : ℕ :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard

/-- **Ruzsa's theorem.** There is an asymptotic basis `A` of order 2 of `ℕ` with
`∑_{n ≤ x} f_2(n)² = O(x)`. -/
theorem ruzsa_just_basis :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  sorry

end Erdos1192
