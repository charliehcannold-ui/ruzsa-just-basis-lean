module

public import Erdos1192

@[expose] public section

/-!
# Solution: Ruzsa's just-basis theorem

The proof is `Erdos1192.ruzsa` (`Erdos1192/Ruzsa.lean`). See the README for an outline.
-/

open Nat Filter Finset Set
open scoped Asymptotics BigOperators

namespace Erdos1192

theorem ruzsa_just_basis :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) :=
  ruzsa

end Erdos1192
