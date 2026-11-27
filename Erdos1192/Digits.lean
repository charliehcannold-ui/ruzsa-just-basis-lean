module

public import Mathlib

@[expose] public section

/-!
# Base-`B` digit vectors (helpers for the `F_p^d` gadget)

For `D : Fin d → ℕ` let `bval B D = ∑_j D_j B^j` (digits are allowed to exceed `B`).

* `exists_digits`: every `x < B^d` is `bval B D` with all `D_j < B`.
* `bval_add_le`: if `D_j + r ≤ r B` for all `j` then `bval B D + r ≤ r B^d`.
* `card_bval_eq_le` (Lemma R of `notes/probabilistic/lifting.md`): at most `r^d` vectors
  `D ∈ [0, rB)^d` have `bval B D = N`.
-/

open Finset

namespace Erdos1192

/-- `∑_j D_j B^j`. -/
def bval (B : ℕ) {d : ℕ} (D : Fin d → ℕ) : ℕ := ∑ j, D j * B ^ (j : ℕ)

lemma bval_cons (B : ℕ) {d : ℕ} (D0 : ℕ) (D : Fin d → ℕ) :
    bval B (Fin.cons D0 D : Fin (d + 1) → ℕ) = D0 + B * bval B D := by
  simp only [bval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

lemma bval_eq_cons (B : ℕ) {d : ℕ} (D : Fin (d + 1) → ℕ) :
    bval B D = D 0 + B * bval B (Fin.tail D) := by
  conv_lhs => rw [← Fin.cons_self_tail D]
  exact bval_cons B _ _

lemma exists_digits {B : ℕ} (hB : 0 < B) :
    ∀ (d x : ℕ), x < B ^ d → ∃ D : Fin d → ℕ, (∀ j, D j < B) ∧ bval B D = x := by
  intro d
  induction d with
  | zero => intro x hx; exact ⟨Fin.elim0, fun j => j.elim0, by simp [bval] at hx ⊢; omega⟩
  | succ d ih =>
    intro x hx
    obtain ⟨D, hD, hval⟩ := ih (x / B) (by
      rw [Nat.div_lt_iff_lt_mul hB]; rw [pow_succ] at hx; exact hx)
    refine ⟨Fin.cons (x % B) D, fun j => Fin.cases (Nat.mod_lt x hB) (fun j => hD j) j, ?_⟩
    rw [bval_cons, hval]
    exact Nat.mod_add_div x B

lemma bval_add_le {B r : ℕ} : ∀ {d : ℕ} (D : Fin d → ℕ), (∀ j, D j + r ≤ r * B) →
    bval B D + r ≤ r * B ^ d := by
  intro d
  induction d with
  | zero => intro D _; simp [bval]
  | succ d ih =>
    intro D hD
    rw [bval_eq_cons]
    have h0 := hD 0
    have h1 := ih (Fin.tail D) (fun j => hD j.succ)
    have h2 : B * (bval B (Fin.tail D) + r) ≤ B * (r * B ^ d) := Nat.mul_le_mul_left B h1
    rw [pow_succ]
    nlinarith

/-- At most `r` numbers in `[0, rB)` have a given residue mod `B`. -/
lemma card_filter_mod_le {B r : ℕ} (hB : 0 < B) (c : ℕ) :
    ((range (r * B)).filter fun x => x % B = c).card ≤ r := by
  calc ((range (r * B)).filter fun x => x % B = c).card ≤ (range r).card := by
        refine Finset.card_le_card_of_injOn (fun x => x / B) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx.1)
        · intro x hx y hy hxy
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
          simp only at hxy
          rw [← Nat.mod_add_div x B, ← Nat.mod_add_div y B, hx.2, hy.2, hxy]
    _ = r := card_range r

/-- **Lemma R.** At most `r^d` vectors `D ∈ [0, rB)^d` have `bval B D = N`. -/
theorem card_bval_eq_le {B r : ℕ} (hB : 0 < B) :
    ∀ (d N : ℕ), ((Fintype.piFinset fun _ : Fin d => range (r * B)).filter
      fun D => bval B D = N).card ≤ r ^ d := by
  classical
  intro d
  induction d with
  | zero =>
    intro N
    calc _ ≤ (univ : Finset (Fin 0 → ℕ)).card := card_le_univ _
      _ = r ^ 0 := by simp
  | succ d ih =>
    intro N
    set F := (range (r * B)).filter fun x => x % B = N % B
    let G : ℕ → Finset (Fin (d + 1) → ℕ) := fun D0 =>
      ((Fintype.piFinset fun _ : Fin d => range (r * B)).filter
        fun D => bval B D = (N - D0) / B).image (fun D => (Fin.cons D0 D : Fin (d + 1) → ℕ))
    have hG : ∀ D0, (G D0).card ≤ r ^ d := fun D0 => card_image_le.trans (ih _)
    have hsub : ((Fintype.piFinset fun _ : Fin (d + 1) => range (r * B)).filter
        fun D => bval B D = N) ⊆ F.biUnion G := by
      intro D hD
      simp only [mem_filter, Fintype.mem_piFinset] at hD
      obtain ⟨hDr, hval⟩ := hD
      rw [bval_eq_cons] at hval
      rw [mem_biUnion]
      refine ⟨D 0, ?_, ?_⟩
      · simp only [F, mem_filter]
        refine ⟨hDr 0, ?_⟩
        rw [← hval, Nat.add_mul_mod_self_left]
      · simp only [G, mem_image]
        refine ⟨Fin.tail D, ?_, Fin.cons_self_tail D⟩
        simp only [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j => hDr j.succ, ?_⟩
        rw [← hval, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hB]
    calc _ ≤ (F.biUnion G).card := card_le_card hsub
      _ ≤ ∑ D0 ∈ F, (G D0).card := card_biUnion_le
      _ ≤ ∑ _D0 ∈ F, r ^ d := Finset.sum_le_sum fun D0 _ => hG D0
      _ = F.card * r ^ d := by rw [sum_const, smul_eq_mul]
      _ ≤ r * r ^ d := Nat.mul_le_mul_right _ (card_filter_mod_le hB _)
      _ = r ^ (d + 1) := by ring

end Erdos1192
