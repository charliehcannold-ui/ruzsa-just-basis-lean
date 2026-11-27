module

public import Erdos1192.Lift

@[expose] public section

/-!
# Descent: a set in ℕ gives mean-square bases of every `ℤ_m` (Prop. D, probabilistic branch)

`descent`: if `A ⊆ ℕ` satisfies both conditions of Erdős #1192 at `r ≥ 1`, then there is `C`
such that every `ℤ_m` (`m ≥ 1`) has an order-`r` basis `B` with `E_r^{ℤ_m}(B) ≤ C m`
(take `B` = image of `A ∩ [0, 2m)` for large `m`, and `B = ℤ_m` for small `m`).

Combined with `lift_of_all_moduli` this gives `erdos_at_iff_zmod`: for each `r ≥ 1`, the
statement of #1192 at `r` is **equivalent** to the finite cyclic-group statement.
-/

open Finset Filter Asymptotics

namespace Erdos1192

/-- Representation count in `ℤ_m`. -/
def zRep {m : ℕ} (r : ℕ) (B : Finset (ZMod m)) (g : ZMod m) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => B).filter fun a => ∑ i, a i = g).card

lemma zEnergy_eq_sum_sq {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m)) :
    zEnergy m r B = ∑ g : ZMod m, zRep r B g ^ 2 := by
  classical
  rw [zEnergy, card_eq_sum_card_fiberwise (f := fun p => ∑ i, p.1 i) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [zRep, sq, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h⟩, rfl⟩; exact ⟨⟨ha, rfl⟩, hb, h.symm⟩
  · rintro ⟨⟨ha, rfl⟩, hb, h⟩; exact ⟨⟨⟨ha, hb⟩, h.symm⟩, rfl⟩

lemma zEnergy_le {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m)) :
    zEnergy m r B ≤ m ^ (2 * r) := by
  classical
  calc zEnergy m r B ≤ ((Fintype.piFinset fun _ : Fin r => B) ×ˢ
        (Fintype.piFinset fun _ : Fin r => B)).card := card_filter_le _ _
    _ ≤ (B.card ^ r) * (B.card ^ r) := by simp [card_product]
    _ ≤ (m ^ r) * (m ^ r) := by
        have : B.card ≤ m := by simpa using card_le_univ B
        gcongr
    _ = m ^ (2 * r) := by ring

lemma isZBasis_univ {m r : ℕ} [NeZero m] (hr : 1 ≤ r) : IsZBasis m r univ := by
  intro g
  refine ⟨Pi.single ⟨0, hr⟩ g, fun _ => mem_univ _, ?_⟩
  simp

/-- Key step: for `T ⊆ [0, 2m)` with image `B` in `ℤ_m`,
`E_r^{ℤ_m}(B) ≤ 2r ∑_{n < 2rm} f_r(n)^2` (`f_r` of any `A ⊇ T`). -/
lemma zEnergy_image_le {m r : ℕ} [NeZero m] (hr : 1 ≤ r) (A : Set ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∈ A ∧ t < 2 * m) :
    zEnergy m r (T.image (fun t : ℕ => (t : ZMod m))) ≤
      2 * r * ∑ n ∈ range (2 * r * m), f_r A r n ^ 2 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set B := T.image (fun t : ℕ => (t : ZMod m))
  -- a lift `B → T`
  have hlift : ∀ b ∈ B, ∃ t ∈ T, (t : ZMod m) = b := fun b hb => by
    simpa [B] using Finset.mem_image.1 hb
  choose! ℓ hℓT hℓ using hlift
  -- pointwise bound on representation counts
  have hrep : ∀ g : ZMod m, zRep r B g ≤ ∑ j ∈ range (2 * r), f_r A r (g.val + j * m) := by
    intro g
    simp_rw [f_r_eq_card]
    refine le_trans ?_ card_biUnion_le
    refine Finset.card_le_card_of_injOn (fun a i => ℓ (a i)) ?_ ?_
    · intro a ha
      simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha
      obtain ⟨haB, hsum⟩ := ha
      have hlt : ∀ i, ℓ (a i) < 2 * m := fun i => (hT _ (hℓT _ (haB i))).2
      set n := ∑ i, ℓ (a i)
      have hn : n < 2 * r * m := by
        calc n ≤ ∑ _i : Fin r, (2 * m - 1) :=
              Finset.sum_le_sum fun i _ => by have := hlt i; omega
          _ = r * (2 * m - 1) := by simp
          _ < 2 * r * m := by
            have : r * (2 * m - 1) + r = 2 * r * m := by
              rw [← Nat.mul_succ]; rw [show (2 * m - 1).succ = 2 * m by omega]; ring
            omega
      have hcast : (n : ZMod m) = g := by
        simp only [n, Nat.cast_sum]
        rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => hℓ _ (haB i)
      have hmod : n % m = g.val := by
        rw [← ZMod.val_natCast, hcast]
      simp only [coe_biUnion, coe_range, Set.mem_iUnion, Set.mem_Iio, mem_coe]
      refine ⟨n / m, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by linarith)
      · rw [mem_repFinset]
        refine ⟨fun i => (hT _ (hℓT _ (haB i))).1, ?_⟩
        rw [← hmod, mul_comm]; exact (Nat.mod_add_div n m).symm
    · intro a ha b hb hab
      simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha hb
      funext i
      have := congrFun hab i
      simp only at this
      rw [← hℓ _ (ha.1 i), ← hℓ _ (hb.1 i), this]
  rw [zEnergy_eq_sum_sq]
  calc ∑ g : ZMod m, zRep r B g ^ 2
      ≤ ∑ g : ZMod m, (∑ j ∈ range (2 * r), f_r A r (g.val + j * m)) ^ 2 :=
        Finset.sum_le_sum fun g _ => Nat.pow_le_pow_left (hrep g) 2
    _ ≤ ∑ g : ZMod m, 2 * r * ∑ j ∈ range (2 * r), f_r A r (g.val + j * m) ^ 2 := by
        refine Finset.sum_le_sum fun g _ => ?_
        have := sq_sum_le_card_mul_sum_sq (s := range (2 * r))
          (f := fun j => f_r A r (g.val + j * m))
        simpa using this
    _ = 2 * r * ∑ n ∈ range (2 * r * m), f_r A r n ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_product']
        refine Finset.sum_nbij' (fun p => p.1.val + p.2 * m)
          (fun n => ((n : ZMod m), n / m)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨g, j⟩ h
          simp only [mem_product, mem_univ, mem_range, true_and] at h
          simp only [mem_range]
          have := ZMod.val_lt g
          nlinarith
        · intro n hn
          simp only [mem_range] at hn
          simp only [mem_product, mem_univ, mem_range, true_and]
          exact Nat.div_lt_of_lt_mul (by linarith)
        · rintro ⟨g, j⟩ _
          simp only [Prod.mk.injEq]
          constructor
          · push_cast; simp
          · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt g), zero_add]
        · intro n _
          simp only [ZMod.val_natCast]
          exact Nat.mod_add_div' n m
        · intro _ _; rfl

/-- **Descent (Prop. D).** -/
theorem descent {r : ℕ} (hr : 1 ≤ r) (A : Set ℕ)
    (h1 : ∀ᶠ n in atTop, f_r A r n > 0)
    (h2 : (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) :
    ∃ C : ℕ, ∀ m, 1 ≤ m →
      ∃ B : Finset (ZMod m), IsZBasis m r B ∧ zEnergy m r B ≤ C * m := by
  classical
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 h1
  obtain ⟨C0, hC0, hb⟩ := h2.exists_pos
  rw [isBigOWith_iff, eventually_atTop] at hb
  obtain ⟨N1, hN1⟩ := hb
  set M0 := max (max N0 N1) 1
  refine ⟨max (M0 ^ (2 * r)) (2 * r * ⌈C0 * (2 * r)⌉₊), fun m hm => ?_⟩
  have : NeZero m := ⟨by omega⟩
  by_cases hsmall : m < M0
  · refine ⟨univ, isZBasis_univ hr, ?_⟩
    calc zEnergy m r univ ≤ m ^ (2 * r) := zEnergy_le r _
      _ ≤ M0 ^ (2 * r) := Nat.pow_le_pow_left hsmall.le _
      _ ≤ M0 ^ (2 * r) * m := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  push Not at hsmall
  have hmN0 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have hmN1 : N1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
  set T := (range (2 * m)).filter (· ∈ A)
  have hT : ∀ t ∈ T, t ∈ A ∧ t < 2 * m := fun t ht => by
    simp only [T, mem_filter, mem_range] at ht; exact ⟨ht.2, ht.1⟩
  refine ⟨T.image (fun t : ℕ => (t : ZMod m)), ?_, ?_⟩
  · -- coverage
    intro g
    have hpos := hN0 (g.val + m) (by omega)
    rw [gt_iff_lt, f_r_pos_iff] at hpos
    obtain ⟨v, hvA, hvs⟩ := hpos
    refine ⟨fun i => (v i : ZMod m), fun i => ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨v i, ?_, rfl⟩
      simp only [T, mem_filter, mem_range]
      refine ⟨?_, hvA i⟩
      have := le_sum_of_tuple v i
      have := ZMod.val_lt g
      omega
    · rw [← Nat.cast_sum, hvs]; push_cast; simp
  · -- energy
    have hle := zEnergy_image_le hr A T hT
    have hsum : (∑ n ∈ range (2 * r * m), f_r A r n ^ 2 : ℕ) ≤ ⌈C0 * (2 * r)⌉₊ * m := by
      have hx : N1 ≤ 2 * r * m := hmN1.trans (by nlinarith)
      have hb := hN1 (2 * r * m) hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
      have hsub : (∑ n ∈ range (2 * r * m), f_r A r n ^ 2 : ℕ) ≤
          ∑ n ∈ range (2 * r * m + 1), f_r A r n ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))
      have : ((∑ n ∈ range (2 * r * m), f_r A r n ^ 2 : ℕ) : ℝ) ≤ ⌈C0 * (2 * r)⌉₊ * m := by
        calc ((∑ n ∈ range (2 * r * m), f_r A r n ^ 2 : ℕ) : ℝ)
            ≤ ((∑ n ∈ range (2 * r * m + 1), f_r A r n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsub
          _ = ∑ n ∈ range (2 * r * m + 1), (f_r A r n : ℝ) ^ 2 := by push_cast; rfl
          _ ≤ C0 * ((2 * r * m : ℕ) : ℝ) := hb
          _ = (C0 * (2 * r)) * m := by push_cast; ring
          _ ≤ ⌈C0 * (2 * r)⌉₊ * m := by gcongr; exact Nat.le_ceil _
      exact_mod_cast this
    calc zEnergy m r (T.image (fun t : ℕ => (t : ZMod m)))
        ≤ 2 * r * ∑ n ∈ range (2 * r * m), f_r A r n ^ 2 := hle
      _ ≤ 2 * r * (⌈C0 * (2 * r)⌉₊ * m) := Nat.mul_le_mul_left _ hsum
      _ = (2 * r * ⌈C0 * (2 * r)⌉₊) * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

/-- **Equivalence (proved).** For each `r ≥ 1`, the statement of Erdős #1192 at `r` holds iff
there is `C` such that every `ℤ_m` (`m ≥ 1`) has an order-`r` basis `B` with `E_r(B) ≤ C m`. -/
theorem erdos_at_iff_zmod {r : ℕ} (hr : 1 ≤ r) :
    (∃ A : Set ℕ, (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ↔
    ∃ C : ℕ, ∀ m, 1 ≤ m →
      ∃ B : Finset (ZMod m), IsZBasis m r B ∧ zEnergy m r B ≤ C * m := by
  constructor
  · rintro ⟨A, h1, h2⟩; exact descent hr A h1 h2
  · rintro ⟨C, hC⟩; exact lift_of_all_moduli hr C hC

/-- The target `erdos_1192` is equivalent to its finite cyclic reformulation. -/
theorem erdos_1192_iff_zmod :
    (∀ r ≥ 2, ∃ A : Set ℕ, (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ))) ↔
    ∀ r ≥ 2, ∃ C : ℕ, ∀ m, 1 ≤ m →
      ∃ B : Finset (ZMod m), IsZBasis m r B ∧ zEnergy m r B ≤ C * m :=
  forall₂_congr fun r hr => erdos_at_iff_zmod (by omega)

end Erdos1192
