/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications for this repository: `public import FormalConjecturesUtil` was replaced by
`public import Mathlib`, and the `@[category …]`,
`@[AMS …]` attributes were removed. The definition `f_r`
and the two test lemmas are otherwise copied verbatim from
`FormalConjectures/ErdosProblems/1192.lean` (google-deepmind/formal-conjectures). The
open statement `erdos_1192` (all `r ≥ 2`) is not included, since this repository only
proves the case `r = 2`.
-/
module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 1192

*References:*
- [erdosproblems.com/1192](https://www.erdosproblems.com/1192)
- [Ru90] Ruzsa, Imre Z., A just basis. Monatsh. Math. (1990), 145--151.
- [Er80] Erdős, Paul, A survey of problems in combinatorial number theory.
  Ann. Discrete Math. 6 (1980), 89--115.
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

/-- The empty sum ($r = 0$) gives exactly one representation of $0$: the empty tuple. -/
theorem erdos_1192.f_r_zero_zero (A : Set ℕ) : f_r A 0 0 = 1 := by
  dsimp [f_r]
  have h : { v : Fin 0 → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = 0 } = { default } := by
    ext v
    simp [eq_iff_true_of_subsingleton]
  rw [h, Set.ncard_singleton]

/-- With an empty set, there are no valid $r$-tuples for $r \geq 1$. -/
theorem erdos_1192.f_r_empty (r n : ℕ) : f_r ∅ (r + 1) n = 0 := by
  dsimp [f_r]
  have h : { v : Fin (r + 1) → ℕ | (∀ i, v i ∈ (∅ : Set ℕ)) ∧ ∑ i, v i = n } = ∅ := by
    ext v
    simp
  rw [h, Set.ncard_empty]

end Erdos1192
