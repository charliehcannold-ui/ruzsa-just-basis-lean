module

public import Erdos1192.Energy

@[expose] public section

/-!
# Minkowski's inequality for `r`-fold additive energies

For finite `S, T ⊆ ℕ` and `r ≥ 1`:

  `E_r(S ∪ T)^{1/(2r)} ≤ E_r(S)^{1/(2r)} + E_r(T)^{1/(2r)}`        (`rEnergy_union_le`)

and hence, for a finite family, `E_r(⋃ S_i)^{1/(2r)} ≤ ∑ E_r(S_i)^{1/(2r)}` (`rEnergy_biUnion_le`).

Proof: embed into `ZMod N` with `N > r · max`, so that `E_r(S) = N⁻¹ ∑_ξ |Ŝ(ξ)|^{2r}` with
`Ŝ(ξ) = ∑_{s ∈ S} ψ(ξ s)` (`ψ = ZMod.stdAddChar`), and apply Minkowski's inequality in `ℓ^{2r}`
(`Real.Lp_add_le`) to `Ŝ + T̂`. This is the "Lemma ∪" used by both lifting arguments.
-/

open Finset ComplexConjugate

namespace Erdos1192

section Fourier

variable {N : ℕ} [NeZero N]

/-- Fourier transform of (the image in `ZMod N` of) a finite set of naturals. -/
noncomputable def hat (N : ℕ) [NeZero N] (S : Finset ℕ) (ξ : ZMod N) : ℂ :=
  ∑ s ∈ S, ZMod.stdAddChar (ξ * (s : ZMod N))

/-- Number of `(a, b) ∈ S^r × S^r` with `∑ a ≡ ∑ b (mod N)`. -/
def modCount (N r : ℕ) (S : Finset ℕ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin r => S) ×ˢ (Fintype.piFinset fun _ : Fin r => S)).filter
    (fun p => ((∑ i, p.1 i : ℕ) : ZMod N) = ((∑ i, p.2 i : ℕ) : ZMod N))).card

lemma addChar_sum {ι : Type*} (ψ : AddChar (ZMod N) ℂ) (s : Finset ι) (f : ι → ZMod N) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma hat_pow (r : ℕ) (S : Finset ℕ) (ξ : ZMod N) :
    hat N S ξ ^ r = ∑ a ∈ Fintype.piFinset (fun _ : Fin r => S),
      ZMod.stdAddChar (ξ * ((∑ i, a i : ℕ) : ZMod N)) := by
  rw [← Fin.prod_const, hat, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum, addChar_sum]

lemma conj_hat_pow (r : ℕ) (S : Finset ℕ) (ξ : ZMod N) :
    conj (hat N S ξ) ^ r = ∑ b ∈ Fintype.piFinset (fun _ : Fin r => S),
      ZMod.stdAddChar (-(ξ * ((∑ i, b i : ℕ) : ZMod N))) := by
  rw [← map_pow, hat_pow, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddChar.map_neg_eq_conj]

/-- **Fourier identity.** `∑_ξ |Ŝ(ξ)|^{2r} = N · #{∑ a ≡ ∑ b (mod N)}`. -/
theorem sum_norm_hat_pow (r : ℕ) (S : Finset ℕ) :
    ∑ ξ : ZMod N, ‖hat N S ξ‖ ^ (2 * r) = (N : ℝ) * modCount N r S := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h1 : ∀ ξ : ZMod N, ((‖hat N S ξ‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin r => S), ∑ b ∈ Fintype.piFinset (fun _ : Fin r => S),
        ZMod.stdAddChar (ξ * (((∑ i, a i : ℕ) : ZMod N) - ((∑ i, b i : ℕ) : ZMod N))) := by
    intro ξ
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow,
      hat_pow, conj_hat_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), sub_eq_zero]
  rw [modCount, Finset.card_filter, Finset.sum_product]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [ZMod.card]

end Fourier

/-- If all elements of `S` are `< L` and `r * L < N`, the count mod `N` is the true energy. -/
lemma modCount_eq_rEnergy {N r L : ℕ} (S : Finset ℕ) (hS : ∀ s ∈ S, s < L) (hN : r * L < N) :
    modCount N r S = rEnergy r S := by
  classical
  unfold modCount rEnergy
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
  have hb : ∀ v : Fin r → ℕ, (∀ i, v i ∈ S) → ∑ i, v i < N := fun v hv =>
    lt_of_le_of_lt (sum_le_mul_of_le v fun i => (hS _ (hv i)).le) (by nlinarith)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hb _ hp.1), Nat.mod_eq_of_lt (hb _ hp.2)]

/-- `E_r` is monotone. -/
lemma rEnergy_mono (r : ℕ) {S T : Finset ℕ} (h : S ⊆ T) : rEnergy r S ≤ rEnergy r T := by
  unfold rEnergy
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
  exact ⟨⟨fun i => h (hp.1.1 i), fun i => h (hp.1.2 i)⟩, hp.2⟩

lemma rEnergy_empty {r : ℕ} (hr : 1 ≤ r) : rEnergy r ∅ = 0 := by
  have : (Fintype.piFinset fun _ : Fin r => (∅ : Finset ℕ)) = ∅ := by
    rw [Fintype.piFinset_eq_empty]; exact ⟨⟨0, hr⟩, rfl⟩
  simp [rEnergy, this]

/-- The `ℓ^{2r}`-norm form: `N^{1/2r} E_r(S)^{1/2r} = (∑_ξ |Ŝ(ξ)|^{2r})^{1/2r}`. -/
lemma rEnergy_rpow_eq {N r L : ℕ} [NeZero N] (S : Finset ℕ) (hS : ∀ s ∈ S, s < L)
    (hN : r * L < N) :
    (N : ℝ) ^ (1 / (2 * r : ℝ)) * (rEnergy r S : ℝ) ^ (1 / (2 * r : ℝ)) =
      (∑ ξ : ZMod N, ‖hat N S ξ‖ ^ (2 * r : ℝ)) ^ (1 / (2 * r : ℝ)) := by
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← modCount_eq_rEnergy S hS hN,
    ← sum_norm_hat_pow]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Real.rpow_natCast]
  push_cast
  rfl

/-- **Minkowski for energies.** `E_r(S ∪ T)^{1/2r} ≤ E_r(S)^{1/2r} + E_r(T)^{1/2r}`. -/
theorem rEnergy_union_le {r : ℕ} (hr : 1 ≤ r) (S T : Finset ℕ) :
    (rEnergy r (S ∪ T) : ℝ) ^ (1 / (2 * r : ℝ)) ≤
      (rEnergy r S : ℝ) ^ (1 / (2 * r : ℝ)) + (rEnergy r T : ℝ) ^ (1 / (2 * r : ℝ)) := by
  classical
  set p : ℝ := 2 * r with hp
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : 1 ≤ p := by rw [hp]; linarith
  have hp0 : 0 < 1 / p := by positivity
  obtain ⟨L, hL⟩ : ∃ L, ∀ s ∈ S ∪ T, s < L :=
    ⟨(S ∪ T).sup id + 1, fun s hs => Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)⟩
  obtain ⟨N, hN, hN0⟩ : ∃ N, r * L < N ∧ N ≠ 0 := ⟨r * L + 1, by omega, by omega⟩
  have : NeZero N := ⟨hN0⟩
  obtain ⟨T', hST, hdisj, hT'⟩ : ∃ T', S ∪ T = S ∪ T' ∧ Disjoint S T' ∧ T' ⊆ T :=
    ⟨T \ S, by simp, Finset.disjoint_sdiff, Finset.sdiff_subset⟩
  have hLS : ∀ s ∈ S, s < L := fun s hs => hL s (Finset.mem_union_left _ hs)
  have hLT' : ∀ s ∈ T', s < L := fun s hs => hL s (Finset.mem_union_right _ (hT' hs))
  have hLU : ∀ s ∈ S ∪ T', s < L := fun s hs => hL s (hST ▸ hs)
  have hNpos : (0 : ℝ) < (N : ℝ) ^ (1 / p) := by positivity
  -- reduce to `S ∪ T'` and `T'`
  have hE : (rEnergy r T' : ℝ) ^ (1 / p) ≤ (rEnergy r T : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast rEnergy_mono r hT') hp0.le
  rw [hST]
  refine le_trans ?_ (add_le_add le_rfl hE)
  rw [← mul_le_mul_iff_of_pos_left hNpos, mul_add, rEnergy_rpow_eq _ hLU hN,
    rEnergy_rpow_eq _ hLS hN, rEnergy_rpow_eq _ hLT' hN]
  have hhat : ∀ ξ : ZMod N, hat N (S ∪ T') ξ = hat N S ξ + hat N T' ξ := fun ξ => by
    simp only [hat]; rw [Finset.sum_union hdisj]
  have := Real.Lp_add_le (s := (Finset.univ : Finset (ZMod N)))
    (f := fun ξ => ‖hat N S ξ‖) (g := fun ξ => ‖hat N T' ξ‖) hp1
  simp only [abs_norm] at this
  refine le_trans ?_ this
  refine Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun ξ _ => ?_) hp0.le
  rw [hhat, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)

/-- **Minkowski for finite unions.** `E_r(⋃_{i ∈ I} S_i)^{1/2r} ≤ ∑_{i ∈ I} E_r(S_i)^{1/2r}`. -/
theorem rEnergy_biUnion_le {ι : Type*} [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r) (I : Finset ι)
    (S : ι → Finset ℕ) :
    (rEnergy r (I.biUnion S) : ℝ) ^ (1 / (2 * r : ℝ)) ≤
      ∑ i ∈ I, (rEnergy r (S i) : ℝ) ^ (1 / (2 * r : ℝ)) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, rEnergy_empty hr, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by positivity)]
  | insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (rEnergy_union_le hr _ _).trans (add_le_add le_rfl ih)

end Erdos1192
