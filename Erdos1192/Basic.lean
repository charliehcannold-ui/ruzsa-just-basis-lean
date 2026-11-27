module

public import Erdos1192.Statement

@[expose] public section

/-!
# Basic infrastructure for `f_r`

* `repSet_finite`: the set of `r`-tuples from `A` summing to `n` is finite (for every `A`,
  in particular for infinite `A`), so `f_r A r n` is a genuine count (no `ncard` junk value).
* `repFinset`: an explicit `Finset` of those tuples, and `f_r_eq_card`.
-/

open Finset

namespace Erdos1192

/-- The set of ordered `r`-tuples from `A` summing to `n` (whose `ncard` is `f_r A r n`). -/
def repSet (A : Set ℕ) (r n : ℕ) : Set (Fin r → ℕ) :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }

lemma f_r_def (A : Set ℕ) (r n : ℕ) : f_r A r n = (repSet A r n).ncard := rfl

/-- Each coordinate of a tuple is at most its sum. -/
lemma le_sum_of_tuple {r : ℕ} (v : Fin r → ℕ) (i : Fin r) : v i ≤ ∑ j, v j :=
  Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

open Classical in
/-- The tuples representing `n`, as a `Finset`. -/
noncomputable def repFinset (A : Set ℕ) (r n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (n + 1)).filter
    (fun v => (∀ i, v i ∈ A) ∧ ∑ i, v i = n)

lemma mem_repFinset {A : Set ℕ} {r n : ℕ} {v : Fin r → ℕ} :
    v ∈ repFinset A r n ↔ (∀ i, v i ∈ A) ∧ ∑ i, v i = n := by
  classical
  unfold repFinset
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1, h2⟩
    have := le_sum_of_tuple v i
    omega

lemma coe_repFinset (A : Set ℕ) (r n : ℕ) : (repFinset A r n : Set (Fin r → ℕ)) = repSet A r n := by
  ext v
  simp [mem_repFinset, repSet]

/-- **Finiteness.** For any `A ⊆ ℕ` (finite or infinite), only finitely many `r`-tuples from
`A` sum to `n`. Hence `f_r A r n` really is the number of representations. -/
theorem repSet_finite (A : Set ℕ) (r n : ℕ) : (repSet A r n).Finite := by
  rw [← coe_repFinset]
  exact (repFinset A r n).finite_toSet

/-- `f_r` is the cardinality of the explicit finset of representations. -/
theorem f_r_eq_card (A : Set ℕ) (r n : ℕ) : f_r A r n = (repFinset A r n).card := by
  rw [f_r_def, ← coe_repFinset, Set.ncard_coe_finset]

/-- `f_r A r n > 0` iff `n` has a representation. -/
theorem f_r_pos_iff (A : Set ℕ) (r n : ℕ) :
    0 < f_r A r n ↔ ∃ v : Fin r → ℕ, (∀ i, v i ∈ A) ∧ ∑ i, v i = n := by
  rw [f_r_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v, mem_repFinset.1 hv⟩
  · rintro ⟨v, hv⟩; exact ⟨v, mem_repFinset.2 hv⟩

/-- `f_r` is monotone in `A`. -/
theorem f_r_mono {A B : Set ℕ} (h : A ⊆ B) (r n : ℕ) : f_r A r n ≤ f_r B r n := by
  rw [f_r_eq_card, f_r_eq_card]
  apply Finset.card_le_card
  intro v hv
  rw [mem_repFinset] at hv ⊢
  exact ⟨fun i => h (hv.1 i), hv.2⟩

end Erdos1192
