module

public import Erdos1192.Basic

@[expose] public section

/-!
# The `r`-fold energy identity

`∑_{n ≤ x} f_r(n)^2` counts pairs of `r`-tuples `(a, b)` from `A` with
`a_1 + ⋯ + a_r = b_1 + ⋯ + b_r ≤ x` (`sum_sq_f_r_eq_card`). Consequently it is sandwiched
between `r`-fold additive energies of truncations of `A`:

  `E_r(A ∩ [0, y]) ≤ ∑_{n ≤ r y} f_r(n)^2` and `∑_{n ≤ x} f_r(n)^2 ≤ E_r(A ∩ [0, x])`,

where `E_r(S) = #{(a, b) ∈ S^r × S^r : ∑ a = ∑ b}` (`rEnergy`).
-/

open Finset

namespace Erdos1192

/-- `r`-fold additive energy of a finite set `S ⊆ ℕ`:
the number of `(a, b) ∈ S^r × S^r` with `a_1 + ⋯ + a_r = b_1 + ⋯ + b_r`. -/
def rEnergy (r : ℕ) (S : Finset ℕ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin r => S) ×ˢ (Fintype.piFinset fun _ : Fin r => S)).filter
    (fun p => ∑ i, p.1 i = ∑ i, p.2 i)).card

open Classical in
/-- The truncation `A ∩ [0, x]` as a finset. -/
noncomputable def trunc (A : Set ℕ) (x : ℕ) : Finset ℕ := (range (x + 1)).filter (· ∈ A)

lemma mem_trunc {A : Set ℕ} {x a : ℕ} : a ∈ trunc A x ↔ a ∈ A ∧ a ≤ x := by
  classical
  simp [trunc, and_comm]

open Classical in
/-- Pairs of representations of a common `n ≤ x`. -/
noncomputable def energyFinset (A : Set ℕ) (r x : ℕ) : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin r => range (x + 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin r => range (x + 1))).filter
    (fun p => (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ A) ∧ ∑ i, p.1 i = ∑ i, p.2 i ∧ ∑ i, p.1 i ≤ x)

lemma mem_energyFinset {A : Set ℕ} {r x : ℕ} {p : (Fin r → ℕ) × (Fin r → ℕ)} :
    p ∈ energyFinset A r x ↔
      (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ A) ∧ ∑ i, p.1 i = ∑ i, p.2 i ∧ ∑ i, p.1 i ≤ x := by
  classical
  unfold energyFinset
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, h1, h2, h3, h4⟩
    · have := le_sum_of_tuple p.1 i; omega
    · have := le_sum_of_tuple p.2 i; omega

/-- **Energy identity.** `∑_{n ≤ x} f_r(n)^2 = #{(a, b) ∈ A^r × A^r : ∑ a = ∑ b ≤ x}`. -/
theorem sum_sq_f_r_eq_card (A : Set ℕ) (r x : ℕ) :
    ∑ n ∈ range (x + 1), f_r A r n ^ 2 = (energyFinset A r x).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p => ∑ i, p.1 i) (t := range (x + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [f_r_eq_card, sq, ← Finset.card_product]
    congr 1
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, mem_energyFinset, Finset.mem_product, mem_repFinset]
    rw [Finset.mem_range] at hn
    constructor
    · rintro ⟨⟨h1, h5⟩, h2, h6⟩
      exact ⟨⟨h1, h2, h5.trans h6.symm, by omega⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, -⟩, h5⟩
      exact ⟨⟨h1, h5⟩, h2, h3.symm.trans h5⟩
  · intro p hp
    rw [Finset.mem_coe, mem_energyFinset] at hp
    rw [Finset.mem_coe, Finset.mem_range]
    show ∑ i, p.1 i < x + 1
    omega

/-- Real-valued form of the energy identity (matching the shape used in `erdos_1192`). -/
theorem sum_sq_f_r_eq_card_real (A : Set ℕ) (r x : ℕ) :
    ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2 = ((energyFinset A r x).card : ℝ) := by
  rw [← sum_sq_f_r_eq_card]
  push_cast
  rfl

/-- Upper sandwich: `∑_{n ≤ x} f_r(n)^2 ≤ E_r(A ∩ [0, x])`. -/
theorem sum_sq_f_r_le_rEnergy (A : Set ℕ) (r x : ℕ) :
    ∑ n ∈ range (x + 1), f_r A r n ^ 2 ≤ rEnergy r (trunc A x) := by
  classical
  rw [sum_sq_f_r_eq_card, rEnergy]
  apply Finset.card_le_card
  intro p hp
  rw [mem_energyFinset] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, mem_trunc]
  refine ⟨⟨fun i => ⟨h1 i, ?_⟩, fun i => ⟨h2 i, ?_⟩⟩, h3⟩
  · exact (le_sum_of_tuple p.1 i).trans h4
  · exact (le_sum_of_tuple p.2 i).trans (h3 ▸ h4)

/-- A tuple with entries `≤ y` has sum `≤ r * y`. -/
lemma sum_le_mul_of_le {r y : ℕ} (v : Fin r → ℕ) (hv : ∀ i, v i ≤ y) : ∑ i, v i ≤ r * y := by
  calc ∑ i, v i ≤ ∑ _i : Fin r, y := Finset.sum_le_sum fun i _ => hv i
    _ = r * y := by simp

/-- Lower sandwich: `E_r(A ∩ [0, y]) ≤ ∑_{n ≤ r y} f_r(n)^2`. -/
theorem rEnergy_le_sum_sq_f_r (A : Set ℕ) (r y : ℕ) :
    rEnergy r (trunc A y) ≤ ∑ n ∈ range (r * y + 1), f_r A r n ^ 2 := by
  classical
  rw [sum_sq_f_r_eq_card, rEnergy]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, mem_trunc] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  rw [mem_energyFinset]
  exact ⟨fun i => (h1 i).1, fun i => (h2 i).1, h3, sum_le_mul_of_le _ fun i => (h1 i).2⟩

/-- Trivial lower bound for the energy: the diagonal `a = b` gives `E_r(S) ≥ |S|^r`. -/
theorem card_pow_le_rEnergy (r : ℕ) (S : Finset ℕ) : S.card ^ r ≤ rEnergy r S := by
  classical
  have : (Fintype.piFinset fun _ : Fin r => S).card = S.card ^ r := by simp
  rw [← this, rEnergy]
  refine Finset.card_le_card_of_injOn (fun v => (v, v)) ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨hv, hv⟩, trivial⟩
  · intro v _ w _ h
    exact (Prod.mk.inj h).1

end Erdos1192
