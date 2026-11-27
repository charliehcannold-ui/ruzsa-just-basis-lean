module

public import Erdos1192.Minkowski

@[expose] public section

/-!
# The lifting lemma: mean-square bases of `ℤ_m` ⇒ the conclusion of Erdős #1192

Formalisation of `notes/algebraic/lifting-lemma.md` (algebraic branch). Essentially the same
statement is Prop. U of `notes/probabilistic/lifting.md`, specialised to cyclic groups.

For `B ⊆ ℤ_m` and `L ≥ 1` let `block m B L = {b̃ + m j : b ∈ B, 1 ≤ j ≤ L}`, where
`b̃ = b.val ∈ [0, m)`.

* `block_covers` (Claim 1): if `rB = ℤ_m` then every `n ∈ [2rm, rLm]` is a sum of `r` elements of
  the block.
* `rEnergy_block_le` (Claim 2): `E_r(block) ≤ L^{2r-1} E_r^{ℤ_m}(B)`.
* `lift` (Theorem): given moduli `m_k ≥ 1` with `2 m_k ≤ m_{k+1} ≤ K m_k` and bases
  `B_k ⊆ ℤ_{m_k}` of order `r ≥ 1` with `E_r^{ℤ_{m_k}}(B_k) ≤ C m_k`, the set
  `A = ⋃_k block m_k B_k (2K)` satisfies the two conditions of `erdos_1192` at `r`.
  The gluing across scales uses Minkowski (`rEnergy_biUnion_le`).
-/

open Finset Filter Asymptotics

namespace Erdos1192

/-- `r`-fold additive energy of `B ⊆ ℤ_m`: `#{(a, b) ∈ B^r × B^r : ∑ a = ∑ b}`. -/
def zEnergy (m r : ℕ) (B : Finset (ZMod m)) : ℕ :=
  (((Fintype.piFinset fun _ : Fin r => B) ×ˢ (Fintype.piFinset fun _ : Fin r => B)).filter
    (fun p => ∑ i, p.1 i = ∑ i, p.2 i)).card

/-- `B` is a basis of order `r` of `ℤ_m`: `rB = ℤ_m`. -/
def IsZBasis (m r : ℕ) (B : Finset (ZMod m)) : Prop :=
  ∀ g : ZMod m, ∃ a : Fin r → ZMod m, (∀ i, a i ∈ B) ∧ ∑ i, a i = g

/-- The block `{b.val + m j : b ∈ B, 1 ≤ j ≤ L}`. -/
def block (m : ℕ) (B : Finset (ZMod m)) (L : ℕ) : Finset ℕ :=
  (B ×ˢ Icc 1 L).image fun q => q.1.val + m * q.2

lemma mem_block {m L a : ℕ} {B : Finset (ZMod m)} :
    a ∈ block m B L ↔ ∃ b ∈ B, ∃ j, 1 ≤ j ∧ j ≤ L ∧ b.val + m * j = a := by
  simp only [block, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨b, j, ⟨hb, hj1, hjL⟩, rfl⟩; exact ⟨b, hb, j, hj1, hjL, rfl⟩
  · rintro ⟨b, hb, j, hj1, hjL, rfl⟩; exact ⟨b, j, ⟨hb, hj1, hjL⟩, rfl⟩

lemma le_of_mem_block {m L a : ℕ} {B : Finset (ZMod m)} (h : a ∈ block m B L) : m ≤ a := by
  obtain ⟨b, -, j, hj1, -, rfl⟩ := mem_block.1 h
  nlinarith

/-- Any `t ∈ [r, rL]` is a sum of `r` integers from `[1, L]`. -/
lemma exists_decomp (L : ℕ) : ∀ (r t : ℕ), r ≤ t → t ≤ r * L →
    ∃ j : Fin r → ℕ, (∀ i, 1 ≤ j i ∧ j i ≤ L) ∧ ∑ i, j i = t := by
  intro r
  induction r with
  | zero => intro t _ ht; exact ⟨Fin.elim0, fun i => i.elim0, by simp at ht ⊢; omega⟩
  | succ r ih =>
    intro t h1 h2
    have hL : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with rfl | h
      · simp at h2; omega
      · exact h
    set j0 := min L (t - (r + 1) + 1) with hj0
    obtain ⟨j, hj, hsum⟩ := ih (t - j0) (by omega) (by
      rw [Nat.succ_mul] at h2
      rcases le_total L (t - (r + 1) + 1) with h | h
      · rw [min_eq_left h] at hj0; omega
      · rw [min_eq_right h] at hj0
        have : r ≤ r * L := Nat.le_mul_of_pos_right r hL
        omega)
    refine ⟨Fin.cons j0 j, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_succ]; exact hj i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hsum]
      omega

/-- **Claim 1 (coverage).** -/
theorem block_covers {m r L : ℕ} [NeZero m] {B : Finset (ZMod m)} (hB : IsZBasis m r B)
    {n : ℕ} (hn1 : 2 * r * m ≤ n) (hn2 : n ≤ r * L * m) :
    ∃ v : Fin r → ℕ, (∀ i, v i ∈ block m B L) ∧ ∑ i, v i = n := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨a, haB, hsum⟩ := hB (n : ZMod m)
  set n0 := ∑ i, (a i).val with hn0
  have hn0le : n0 ≤ r * (m - 1) := by
    have := sum_le_mul_of_le (y := m - 1) (fun i => (a i).val) (fun i => by
      have := ZMod.val_lt (a i); omega)
    simpa [hn0] using this
  have hn0n : n0 ≤ n := by
    have : r * (m - 1) ≤ 2 * r * m := by
      calc r * (m - 1) ≤ r * m := Nat.mul_le_mul_left r (Nat.sub_le m 1)
        _ ≤ 2 * r * m := by nlinarith
    exact hn0le.trans (this.trans hn1)
  have hcast : (n0 : ZMod m) = (n : ZMod m) := by
    rw [hn0, Nat.cast_sum]; simp only [ZMod.natCast_val, ZMod.cast_id', id]; exact hsum
  have hdvd : m ∣ n - n0 := by
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hcast.symm)
  obtain ⟨t, ht⟩ := hdvd
  have hrm : r * (m - 1) + r ≤ r * m := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left r (by omega)
  have hnt : n = n0 + m * t := by omega
  have hrm' : r * (m - 1) ≤ r * m := Nat.mul_le_mul_left r (Nat.sub_le m 1)
  have h2rm : 2 * r * m = r * m + r * m := by ring
  have hmr : m * r = r * m := Nat.mul_comm m r
  have ht1 : r ≤ t := by
    by_contra h
    push Not at h
    have : m * t ≤ m * (r - 1) := Nat.mul_le_mul_left m (by omega)
    have h3 : m * (r - 1) + m = m * r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp at h
      · rw [← Nat.mul_succ]; congr 1; omega
    omega
  have ht2 : t ≤ r * L := by
    by_contra h
    push Not at h
    have : m * (r * L + 1) ≤ m * t := Nat.mul_le_mul_left m h
    have h4 : m * (r * L + 1) = r * L * m + m := by ring
    omega
  obtain ⟨j, hj, hjsum⟩ := exists_decomp L r t ht1 ht2
  refine ⟨fun i => (a i).val + m * j i, fun i => mem_block.2 ⟨a i, haB i, j i, (hj i).1,
    (hj i).2, rfl⟩, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hjsum, ← hn0]
  omega

/-- Decoding block elements: residue and digit. -/
lemma block_decode {m L a : ℕ} [NeZero m] {B : Finset (ZMod m)} (h : a ∈ block m B L) :
    ((a : ZMod m)) ∈ B ∧ 1 ≤ a / m ∧ a / m ≤ L ∧ ((a : ZMod m)).val + m * (a / m) = a := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨b, hb, j, hj1, hjL, rfl⟩ := mem_block.1 h
  have hcast : ((b.val + m * j : ℕ) : ZMod m) = b := by
    push_cast; simp
  have hdiv : (b.val + m * j) / m = j := by
    rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt b), zero_add]
  rw [hcast, hdiv]
  exact ⟨hb, hj1, hjL, rfl⟩

/-- **Claim 2 (energy of a block).** `E_r(block) ≤ L^{2r-1} E_r^{ℤ_m}(B)` (stated for `r + 1`). -/
theorem rEnergy_block_le {m r L : ℕ} [NeZero m] (B : Finset (ZMod m)) :
    rEnergy (r + 1) (block m B L) ≤ zEnergy m (r + 1) B * L ^ (r + 1) * L ^ r := by
  classical
  set S := block m B L
  set Z := ((Fintype.piFinset fun _ : Fin (r + 1) => B) ×ˢ
    (Fintype.piFinset fun _ : Fin (r + 1) => B)).filter (fun p => ∑ i, p.1 i = ∑ i, p.2 i)
  set J1 := Fintype.piFinset fun _ : Fin (r + 1) => Icc 1 L
  set J2 := Fintype.piFinset fun _ : Fin r => Icc 1 L
  have hcard : (Z ×ˢ J1 ×ˢ J2).card = zEnergy m (r + 1) B * L ^ (r + 1) * L ^ r := by
    simp [Z, J1, J2, zEnergy, Finset.card_product, mul_assoc]
  rw [← hcard, rEnergy]
  refine Finset.card_le_card_of_injOn
    (fun p => (((fun i => ((p.1 i : ℕ) : ZMod m)), (fun i => ((p.2 i : ℕ) : ZMod m))),
      (fun i => p.1 i / m), (fun i => p.2 i.succ / m))) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Z, J1, J2, Finset.mem_filter,
      Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨⟨⟨fun i => (block_decode (h1 i)).1, fun i => (block_decode (h2 i)).1⟩, ?_⟩,
      fun i => ⟨(block_decode (h1 i)).2.1, (block_decode (h1 i)).2.2.1⟩,
      fun i => ⟨(block_decode (h2 i.succ)).2.1, (block_decode (h2 i.succ)).2.2.1⟩⟩
    rw [← Nat.cast_sum, ← Nat.cast_sum, h3]
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq]
      at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨⟨g1, g2⟩, g3⟩ := hq
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hpq
    have key : ∀ x y : ℕ, x ∈ S → y ∈ S → (x : ZMod m) = (y : ZMod m) → x / m = y / m → x = y :=
      fun x y hx hy he hd => by
        rw [← (block_decode hx).2.2.2, ← (block_decode hy).2.2.2, he, hd]
    have hfst : p.1 = q.1 := funext fun i =>
      key _ _ (h1 i) (g1 i) (congrFun e1 i) (congrFun e3 i)
    have hsnd_succ : ∀ i : Fin r, p.2 i.succ = q.2 i.succ := fun i =>
      key _ _ (h2 i.succ) (g2 i.succ) (congrFun e2 i.succ) (congrFun e4 i)
    have hsnd0 : p.2 0 = q.2 0 := by
      have a1 : ∑ i, p.2 i = ∑ i, q.2 i := by rw [← h3, ← g3, hfst]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at a1
      have : ∑ i : Fin r, p.2 i.succ = ∑ i : Fin r, q.2 i.succ :=
        Finset.sum_congr rfl fun i _ => hsnd_succ i
      omega
    exact Prod.ext hfst (funext fun i => Fin.cases hsnd0 hsnd_succ i)

/-- Geometric-type sum: if `2 m_k ≤ m_{k+1}` then `∑_{k ≤ J} m_k^t ≤ c m_J^t`,
`c = (1 - 2^{-t})⁻¹`. -/
lemma sum_rpow_le_geom {m : ℕ → ℕ} (hgrow : ∀ k, 2 * m k ≤ m (k + 1)) {t : ℝ} (ht : 0 < t) :
    ∀ J, ∑ k ∈ range (J + 1), ((m k : ℝ)) ^ t ≤
      (1 - (2 : ℝ) ^ (-t))⁻¹ * (m J : ℝ) ^ t := by
  have h2t : (2 : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2t0 : 0 < (2 : ℝ) ^ (-t) := by positivity
  have hc1 : 1 ≤ (1 - (2 : ℝ) ^ (-t))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith)]; simp; linarith
  have hc : (1 - (2 : ℝ) ^ (-t))⁻¹ * (2 : ℝ) ^ (-t) + 1 = (1 - (2 : ℝ) ^ (-t))⁻¹ := by
    field_simp; ring
  intro J
  induction J with
  | zero =>
    simp only [zero_add, range_one, sum_singleton]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) t) hc1
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hmJ : (m J : ℝ) ^ t ≤ (2 : ℝ) ^ (-t) * (m (J + 1) : ℝ) ^ t := by
      have : (m J : ℝ) ≤ (2 : ℝ)⁻¹ * (m (J + 1) : ℝ) := by
        have := hgrow J; have : (2 * m J : ℝ) ≤ m (J + 1) := by exact_mod_cast this
        linarith
      calc (m J : ℝ) ^ t ≤ ((2 : ℝ)⁻¹ * (m (J + 1) : ℝ)) ^ t :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) this ht.le
        _ = (2 : ℝ) ^ (-t) * (m (J + 1) : ℝ) ^ t := by
            rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), Real.rpow_neg (by norm_num),
              Real.inv_rpow (by norm_num)]
    have hpos : 0 ≤ (m (J + 1) : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg _) t
    calc ∑ k ∈ range (J + 1), (m k : ℝ) ^ t + (m (J + 1) : ℝ) ^ t
        ≤ (1 - (2 : ℝ) ^ (-t))⁻¹ * ((2 : ℝ) ^ (-t) * (m (J + 1) : ℝ) ^ t) +
          (m (J + 1) : ℝ) ^ t := by gcongr; exact ih.trans (by gcongr)
      _ = ((1 - (2 : ℝ) ^ (-t))⁻¹ * (2 : ℝ) ^ (-t) + 1) * (m (J + 1) : ℝ) ^ t := by ring
      _ = _ := by rw [hc]

/-- **The lifting lemma.** Mean-square-bounded order-`r` bases of `ℤ_{m_k}` along moduli with
`2 m_k ≤ m_{k+1} ≤ K m_k` give a set `A ⊆ ℕ` satisfying both conditions of Erdős #1192 at `r`. -/
theorem lift {r : ℕ} (hr : 1 ≤ r) (C K : ℕ) (m : ℕ → ℕ) (hm0 : 1 ≤ m 0)
    (hgrow : ∀ k, 2 * m k ≤ m (k + 1)) (hgap : ∀ k, m (k + 1) ≤ K * m k)
    (hB : ∀ k, ∃ B : Finset (ZMod (m k)), IsZBasis (m k) r B ∧ zEnergy (m k) r B ≤ C * m k) :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hmpos : ∀ k, 1 ≤ m k := by
    intro k; induction k with
    | zero => exact hm0
    | succ k ih => have := hgrow k; omega
  have hmk : ∀ k, k < m k := by
    intro k; induction k with
    | zero => omega
    | succ k ih => have := hgrow k; omega
  have hmmono : ∀ i j, i ≤ j → m i ≤ m j := by
    intro i j hij; induction hij with
    | refl => exact le_refl _
    | @step k _ ih => exact ih.trans (show m k ≤ m (k + 1) by have := hgrow k; omega)
  have : ∀ k, NeZero (m k) := fun k => ⟨by have := hmpos k; omega⟩
  choose B hBbasis hBen using hB
  set L := 2 * K with hL
  let S : ℕ → Finset ℕ := fun k => block (m k) (B k) L
  refine ⟨{a | ∃ k, a ∈ S k}, ?_, ?_⟩
  · -- coverage
    rw [eventually_atTop]
    refine ⟨2 * (r' + 1) * m 0, fun n hn => ?_⟩
    have hex : ∃ j, n < 2 * (r' + 1) * m j := ⟨n, by nlinarith [hmk n]⟩
    set j := Nat.find hex
    have hj : n < 2 * (r' + 1) * m j := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h; have := hj; rw [h] at this; omega
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk1 : 2 * (r' + 1) * m k ≤ n := by
      have := Nat.find_min hex (show k < j by omega); omega
    have hk2 : n ≤ (r' + 1) * L * m k := by
      have h1 := hgap k
      rw [hk] at hj
      have : 2 * (r' + 1) * m (k + 1) ≤ (r' + 1) * L * m k := by
        rw [hL]; nlinarith
      omega
    obtain ⟨v, hv, hvs⟩ := block_covers (hBbasis k) hk1 hk2
    rw [gt_iff_lt, f_r_pos_iff]
    exact ⟨v, fun i => ⟨k, hv i⟩, hvs⟩
  · -- energy
    set p : ℝ := 2 * ((r' + 1 : ℕ) : ℝ) with hp
    have hp0 : 0 < p := by rw [hp]; positivity
    set t : ℝ := 1 / p with ht
    have ht0 : 0 < t := by positivity
    set D : ℝ := ((C * L ^ (r' + 1) * L ^ r' : ℕ) : ℝ) with hD
    set c : ℝ := (1 - (2 : ℝ) ^ (-t))⁻¹ with hc
    have hc0 : 0 ≤ c := by
      have : (2 : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      rw [hc]; exact inv_nonneg.2 (by linarith)
    have hblock : ∀ k, (rEnergy (r' + 1) (S k) : ℝ) ≤ D * m k := by
      intro k
      have h1 := rEnergy_block_le (r := r') (L := L) (B k)
      have h2 := hBen k
      rw [hD]
      have : rEnergy (r' + 1) (S k) ≤ C * L ^ (r' + 1) * L ^ r' * m k := by
        calc rEnergy (r' + 1) (S k) ≤ zEnergy (m k) (r' + 1) (B k) * L ^ (r' + 1) * L ^ r' := h1
          _ ≤ (C * m k) * L ^ (r' + 1) * L ^ r' := by gcongr
          _ = _ := by ring
      exact_mod_cast this
    refine IsBigO.of_bound (D * c ^ p) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hex : ∃ J, x < m J := ⟨x, hmk x⟩
    set J := Nat.find hex
    have hJ : ∀ k, k < J ↔ m k ≤ x := by
      intro k
      constructor
      · intro h; have := Nat.find_min hex h; omega
      · intro h; by_contra h'; push Not at h'
        exact absurd h (not_le.2 (lt_of_lt_of_le (Nat.find_spec hex) (hmmono _ _ h')))
    -- the truncation lives in the first `J` blocks
    have hsub : trunc {a | ∃ k, a ∈ S k} x ⊆ (range J).biUnion S := by
      intro a ha
      rw [mem_trunc] at ha
      obtain ⟨⟨k, hk⟩, hax⟩ := ha
      rw [Finset.mem_biUnion]
      exact ⟨k, Finset.mem_range.2 ((hJ k).2 ((le_of_mem_block hk).trans hax)), hk⟩
    have hE : (∑ n ∈ range (x + 1), (f_r {a | ∃ k, a ∈ S k} (r' + 1) n : ℝ) ^ 2) ≤
        (rEnergy (r' + 1) ((range J).biUnion S) : ℝ) := by
      have := (sum_sq_f_r_le_rEnergy {a | ∃ k, a ∈ S k} (r' + 1) x).trans
        (rEnergy_mono (r' + 1) hsub)
      exact_mod_cast this
    refine hE.trans ?_
    set E : ℝ := (rEnergy (r' + 1) ((range J).biUnion S) : ℝ)
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    -- Minkowski + geometric sum
    have hMink : E ^ t ≤ D ^ t * c * (x : ℝ) ^ t := by
      have h1 := rEnergy_biUnion_le (by omega : 1 ≤ r' + 1) (range J) S
      have hpt : (1 / (2 * ((r' + 1 : ℕ) : ℝ))) = t := by rw [ht, hp]
      rw [hpt] at h1
      refine h1.trans ?_
      have h2 : ∑ k ∈ range J, (rEnergy (r' + 1) (S k) : ℝ) ^ t ≤
          ∑ k ∈ range J, D ^ t * (m k : ℝ) ^ t := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hblock k) ht0.le
      refine h2.trans ?_
      rw [← Finset.mul_sum, mul_assoc]
      gcongr
      rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
      · rw [hJ0]; simp; positivity
      · obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
        rw [hJ']
        refine (sum_rpow_le_geom hgrow ht0 J').trans ?_
        rw [← hc]
        gcongr
        exact_mod_cast (hJ J').1 (by omega)
    -- raise to the power `p`
    have hpt1 : t * p = 1 := by rw [ht]; field_simp
    calc E = (E ^ t) ^ p := by rw [← Real.rpow_mul hE0, hpt1, Real.rpow_one]
      _ ≤ (D ^ t * c * (x : ℝ) ^ t) ^ p := Real.rpow_le_rpow (by positivity) hMink hp0.le
      _ = D * c ^ p * x := by
        have hD0 : 0 ≤ D := by positivity
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hc0,
          ← Real.rpow_mul hD0, ← Real.rpow_mul (Nat.cast_nonneg _), hpt1, Real.rpow_one,
          Real.rpow_one]

/-- Lifting with all moduli available (take `m_k = 2^k`). -/
theorem lift_of_all_moduli {r : ℕ} (hr : 1 ≤ r) (C : ℕ)
    (h : ∀ m, 1 ≤ m → ∃ B : Finset (ZMod m), IsZBasis m r B ∧ zEnergy m r B ≤ C * m) :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) :=
  lift hr C 2 (fun k => 2 ^ k) (by simp) (fun k => by rw [pow_succ]; omega)
    (fun k => by rw [pow_succ]; omega) (fun k => h _ Nat.one_le_two_pow)

/-- **Reduction of Erdős #1192 to finite cyclic groups (proved).** If for every `r ≥ 2` there is
`C` such that every `ℤ_m` has an order-`r` basis `B` with `E_r(B) ≤ C m`, then the target
statement `erdos_1192` holds. -/
theorem erdos_1192_of_zmod
    (h : ∀ r ≥ 2, ∃ C : ℕ, ∀ m, 1 ≤ m →
      ∃ B : Finset (ZMod m), IsZBasis m r B ∧ zEnergy m r B ≤ C * m) :
    ∀ r ≥ 2, ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  intro r hr
  obtain ⟨C, hC⟩ := h r hr
  exact lift_of_all_moduli (by omega) C hC

end Erdos1192
