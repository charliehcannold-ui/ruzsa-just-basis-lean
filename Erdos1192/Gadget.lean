module

public import Erdos1192.Descent
public import Erdos1192.Digits

@[expose] public section

/-!
# From bases of `F_p^d` to bases of `ℤ_M`, `M = (2p)^d` (the carry-bit gadget)

Formalisation of the single-scale gadget of Prop. U in `notes/probabilistic/lifting.md`.
For `A ⊆ G = (ZMod p)^d` put `B = 2p`, `M = B^d`, and

  `φ(a, e) = ∑_j (ã_j + p e_j) B^j`,  `a ∈ A`, `e ∈ {0,1}^d`,  `gadget A = {φ(a,e) mod M}`.

* `gadget_isZBasis` (Lemma U1, mod-`M` form): if `rA = G` (`r ≥ 1`), then `r · gadget A = ℤ_M`.
* `zEnergy_gadget_le` (Lemma U2): `E_r^{ℤ_M}(gadget A) ≤ 2r · r^d · 4^{dr} · (2r)^d · E_r^G(A)`.

Together with `lift` this turns any family of bases of `F_p^d` (fixed `d`, all large primes `p`)
with `E_r ≤ C p^d` into a solution of #1192 at `r` (`erdos_at_of_fp`, in `LiftFp.lean`).
-/

open Finset

namespace Erdos1192

section Group

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- `r`-fold energy in an abelian group. -/
def gEnergy (r : ℕ) (A : Finset G) : ℕ :=
  (((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin r => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

/-- `A` is a basis of order `r` of `G`. -/
def IsGBasis (r : ℕ) (A : Finset G) : Prop :=
  ∀ g : G, ∃ a : Fin r → G, (∀ i, a i ∈ A) ∧ ∑ i, a i = g

/-- Representation count in `G`. -/
def gRep (r : ℕ) (A : Finset G) (g : G) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => A).filter fun a => ∑ i, a i = g).card

lemma gEnergy_eq_sum_sq [Fintype G] (r : ℕ) (A : Finset G) :
    gEnergy r A = ∑ g : G, gRep r A g ^ 2 := by
  rw [gEnergy, card_eq_sum_card_fiberwise (f := fun q => ∑ i, q.1 i) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [gRep, sq, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h⟩, rfl⟩; exact ⟨⟨ha, rfl⟩, hb, h.symm⟩
  · rintro ⟨⟨ha, rfl⟩, hb, h⟩; exact ⟨⟨⟨ha, hb⟩, h.symm⟩, rfl⟩

end Group

section Gadget

variable {p d : ℕ} [NeZero p]

/-- Tokens: a point of `F_p^d` together with carry bits. -/
abbrev Tok (p d : ℕ) := (Fin d → ZMod p) × (Fin d → Fin 2)

/-- Digit `j` of a token: `ã_j + p e_j ∈ [0, 2p)`. -/
def digit (t : Tok p d) (j : Fin d) : ℕ := (t.1 j).val + p * (t.2 j).val

/-- The integer attached to a token. -/
def phi (t : Tok p d) : ℕ := bval (2 * p) (digit t)

/-- Column sums of digits of an `r`-tuple of tokens. -/
def dsum {r : ℕ} (t : Fin r → Tok p d) : Fin d → ℕ := fun j => ∑ i, digit (t i) j

lemma digit_le (t : Tok p d) (j : Fin d) : digit t j + 1 ≤ 2 * p := by
  have h1 := ZMod.val_lt (t.1 j)
  have h2 : (t.2 j).val ≤ 1 := by have := (t.2 j).isLt; omega
  unfold digit
  have : p * (t.2 j).val ≤ p := by nlinarith
  omega

lemma sum_phi {r : ℕ} (t : Fin r → Tok p d) : ∑ i, phi (t i) = bval (2 * p) (dsum t) := by
  simp only [phi, bval, dsum, Finset.sum_mul]
  exact Finset.sum_comm

lemma dsum_le {r : ℕ} (t : Fin r → Tok p d) (j : Fin d) : dsum t j + r ≤ r * (2 * p) := by
  have := Finset.sum_le_sum (s := univ) fun i (_ : i ∈ univ) => digit_le (t i) j
  simp only [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at this
  simpa [dsum, mul_comm] using this

lemma dsum_cast {r : ℕ} (t : Fin r → Tok p d) (j : Fin d) :
    ((dsum t j : ℕ) : ZMod p) = ∑ i, (t i).1 j := by
  simp [dsum, digit]

lemma sum_phi_lt {r : ℕ} (hr : 1 ≤ r) (t : Fin r → Tok p d) :
    ∑ i, phi (t i) < r * (2 * p) ^ d := by
  rw [sum_phi]
  have := bval_add_le (B := 2 * p) (r := r) (dsum t) (dsum_le t)
  omega

lemma phi_lt (t : Tok p d) : phi t < (2 * p) ^ d := by
  have := sum_phi_lt (r := 1) le_rfl (fun _ => t)
  simpa using this

instance instNeZeroM : NeZero ((2 * p) ^ d) :=
  ⟨pow_ne_zero _ (by have := NeZero.ne p; omega)⟩

/-- The integer gadget `S = φ(A × {0,1}^d) ⊆ [0, M)`. -/
def gadgetNat (A : Finset (Fin d → ZMod p)) : Finset ℕ := (A ×ˢ univ).image phi

/-- The gadget in `ℤ_M`. -/
def gadget (A : Finset (Fin d → ZMod p)) : Finset (ZMod ((2 * p) ^ d)) :=
  (gadgetNat A).image fun n : ℕ => (n : ZMod ((2 * p) ^ d))

lemma bval_add (B : ℕ) {d : ℕ} (D E : Fin d → ℕ) : bval B (D + E) = bval B D + bval B E := by
  simp [bval, add_mul, Finset.sum_add_distrib]

lemma sum_ite_lt (k : ℕ) {r : ℕ} (h : k ≤ r) :
    ∑ i : Fin r, (if (i : ℕ) < k then 1 else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) r, Finset.sum_boole]
  have : (range r).filter (· < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  simp [this]

/-- **Lemma U1 (coverage).** -/
theorem gadget_isZBasis {r : ℕ} (hr : 1 ≤ r) {A : Finset (Fin d → ZMod p)}
    (hA : IsGBasis r A) : IsZBasis ((2 * p) ^ d) r (gadget A) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  intro c
  set s0 : Fin d → ℕ := fun _ => p * r'
  set x := (c - ((bval (2 * p) s0 : ℕ) : ZMod ((2 * p) ^ d))).val
  obtain ⟨dd, hdd, hval⟩ := exists_digits (by omega : 0 < 2 * p) d x (ZMod.val_lt _)
  set D : Fin d → ℕ := dd + s0
  have hD : bval (2 * p) D = x + bval (2 * p) s0 := by rw [bval_add, hval]
  obtain ⟨a, haA, hasum⟩ := hA (fun j => ((D j : ℕ) : ZMod p))
  set T : Fin d → ℕ := fun j => ∑ i, (a i j).val
  -- column analysis
  have hcol : ∀ j, ∃ k, k ≤ r' + 1 ∧ D j = T j + p * k := by
    intro j
    have hTmod : T j % p = D j % p := by
      have : ((T j : ℕ) : ZMod p) = ((D j : ℕ) : ZMod p) := by
        simp only [T, Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id]
        have := congrFun hasum j
        simpa [Finset.sum_apply] using this
      rwa [ZMod.natCast_eq_natCast_iff'] at this
    have hTle : T j + (r' + 1) ≤ (r' + 1) * p := by
      have := Finset.sum_le_sum (s := univ) fun i (_ : i ∈ univ) =>
        (show (a i j).val + 1 ≤ p from ZMod.val_lt _)
      simp only [Finset.sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at this
      simpa [T, mul_comm] using this
    have hDlo : r' * p ≤ D j := by simp [D, s0, mul_comm]
    have hDhi : D j < (r' + 2) * p := by
      have := hdd j
      simp only [D, s0, Pi.add_apply]
      have : (r' + 2) * p = p * r' + 2 * p := by ring
      omega
    have hTq : T j / p ≤ r' :=
      Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp).2 (by linarith [hTle]))
    have hDq : r' ≤ D j / p := (Nat.le_div_iff_mul_le hp).2 hDlo
    have hDq2 : D j / p ≤ r' + 1 := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp).2 hDhi)
    refine ⟨D j / p - T j / p, le_trans (Nat.sub_le _ _) hDq2, ?_⟩
    have e1 := Nat.mod_add_div (D j) p
    have e2 := Nat.mod_add_div (T j) p
    have hmul : p * (D j / p - T j / p) = p * (D j / p) - p * (T j / p) := Nat.mul_sub _ _ _
    have hle : p * (T j / p) ≤ p * (D j / p) := Nat.mul_le_mul_left p (by omega)
    omega
  choose k hkr hk using hcol
  set e : Fin (r' + 1) → Fin d → Fin 2 := fun i j => if (i : ℕ) < k j then 1 else 0
  set t : Fin (r' + 1) → Tok p d := fun i => (a i, e i)
  have hdsum : dsum t = D := by
    funext j
    simp only [dsum, digit, t, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hk j]
    congr 2
    rw [← sum_ite_lt (k j) (hkr j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    split_ifs <;> rfl
  refine ⟨fun i => ((phi (t i) : ℕ) : ZMod ((2 * p) ^ d)), fun i => ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨phi (t i), ?_, rfl⟩
    exact Finset.mem_image.2 ⟨t i, Finset.mem_product.2 ⟨haA i, mem_univ _⟩, rfl⟩
  · rw [← Nat.cast_sum, sum_phi, hdsum, hD]
    push_cast
    simp [x]

/-- `Ω = [0, 2rp)^d`, the range of digit-sum vectors. -/
def Omega (p d r : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => range (2 * r * p)

lemma dsum_mem_Omega {r : ℕ} (hr : 1 ≤ r) (t : Fin r → Tok p d) : dsum t ∈ Omega p d r := by
  simp only [Omega, Fintype.mem_piFinset, mem_range]
  intro j
  have := dsum_le t j
  nlinarith

/-- Tuples of tokens with prescribed digit-sum vector. -/
def NF {r : ℕ} (A : Finset (Fin d → ZMod p)) (D : Fin d → ℕ) : Finset (Fin r → Tok p d) :=
  (Fintype.piFinset fun _ : Fin r => A ×ˢ (univ : Finset (Fin d → Fin 2))).filter
    fun t => dsum t = D

/-- `N(D) ≤ 2^{dr} R_A(D mod p)`. -/
lemma card_NF_le {r : ℕ} (A : Finset (Fin d → ZMod p)) (D : Fin d → ℕ) :
    (NF (r := r) A D).card ≤ gRep r A (fun j => ((D j : ℕ) : ZMod p)) * 2 ^ (d * r) := by
  classical
  have hu : (univ : Finset (Fin r → Fin d → Fin 2)).card = 2 ^ (d * r) := by
    simp [pow_mul]
  rw [← hu, gRep, ← card_product]
  refine Finset.card_le_card_of_injOn (fun t => ((fun i => (t i).1), (fun i => (t i).2))) ?_ ?_
  · intro t ht
    simp only [NF, coe_filter, Fintype.mem_piFinset, mem_product, mem_univ, and_true,
      Set.mem_ofPred_eq] at ht
    simp only [coe_product, coe_filter, Fintype.mem_piFinset, Set.mem_prod, Set.mem_ofPred_eq,
      coe_univ, Set.mem_univ, and_true]
    refine ⟨fun i => ht.1 i, ?_⟩
    funext j
    rw [← ht.2, dsum_cast]
    simp [Finset.sum_apply]
  · intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    exact Prod.ext (congrFun h.1 i) (congrFun h.2 i)

/-- Integer energy of the gadget, as a count of token tuples. -/
lemma rEnergy_gadgetNat_le {r : ℕ} (hr : 1 ≤ r) (A : Finset (Fin d → ZMod p)) :
    rEnergy r (gadgetNat A) ≤ r ^ d * ∑ D ∈ Omega p d r, (NF (r := r) A D).card ^ 2 := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set Ω := Omega p d r
  set TT := Fintype.piFinset fun _ : Fin r => A ×ˢ (univ : Finset (Fin d → Fin 2))
  -- lift naturals of the gadget back to tokens
  have hlift : ∀ n ∈ gadgetNat A, ∃ t ∈ A ×ˢ (univ : Finset (Fin d → Fin 2)), phi t = n :=
    fun n hn => Finset.mem_image.1 hn
  choose! ℓ hℓA hℓ using hlift
  -- Step 1: inject into token pairs with equal `bval ∘ dsum`
  set P := (TT ×ˢ TT).filter fun q => bval (2 * p) (dsum q.1) = bval (2 * p) (dsum q.2)
  have h1 : rEnergy r (gadgetNat A) ≤ P.card := by
    unfold rEnergy
    refine Finset.card_le_card_of_injOn (fun q => ((fun i => ℓ (q.1 i)), (fun i => ℓ (q.2 i))))
      ?_ ?_
    · intro q hq
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hq
      simp only [P, TT, coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq]
      refine ⟨⟨fun i => mem_product.1 (hℓA _ (hq.1.1 i)), fun i => mem_product.1 (hℓA _ (hq.1.2 i))⟩, ?_⟩
      rw [← sum_phi, ← sum_phi]
      simp only [hℓ _ (hq.1.1 _), hℓ _ (hq.1.2 _)]
      exact hq.2
    · intro q hq q' hq' h
      simp only [coe_filter, mem_product, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hq hq'
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · rw [← hℓ _ (hq.1.1 i), ← hℓ _ (hq'.1.1 i), congrFun h.1 i]
      · rw [← hℓ _ (hq.1.2 i), ← hℓ _ (hq'.1.2 i), congrFun h.2 i]
  -- Step 2: split `P` by digit-sum vectors
  have h2 : P.card = ∑ D ∈ Ω, ∑ D' ∈ Ω,
      (if bval (2 * p) D = bval (2 * p) D' then (NF (r := r) A D).card * (NF (r := r) A D').card
        else 0) := by
    rw [card_eq_sum_card_fiberwise (f := fun q => (dsum q.1, dsum q.2)) (t := Ω ×ˢ Ω)
      (fun q _ => mem_product.2 ⟨dsum_mem_Omega hr _, dsum_mem_Omega hr _⟩), sum_product]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun D' _ => ?_
    split_ifs with hDD
    · rw [← card_product]
      congr 1
      ext ⟨t, t'⟩
      simp only [P, TT, NF, mem_filter, mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, -⟩, rfl, rfl⟩; exact ⟨⟨h1, rfl⟩, h2, rfl⟩
      · rintro ⟨⟨h1, rfl⟩, h2, rfl⟩; exact ⟨⟨⟨h1, h2⟩, hDD⟩, rfl, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro ⟨t, t'⟩ ht ⟨rfl, rfl⟩
      simp only [P, mem_filter] at ht
      exact hDD ht.2
  -- Step 3: AM-GM and symmetry
  set N : (Fin d → ℕ) → ℕ := fun D => (NF (r := r) A D).card
  set c : (Fin d → ℕ) → (Fin d → ℕ) → Prop := fun D D' => bval (2 * p) D = bval (2 * p) D'
  have h3 : ∑ D ∈ Ω, ∑ D' ∈ Ω, (if c D D' then N D * N D' else 0) ≤
      ∑ D ∈ Ω, ∑ D' ∈ Ω, (if c D D' then N D ^ 2 else 0) := by
    have hsym : ∑ D ∈ Ω, ∑ D' ∈ Ω, (if c D D' then N D' ^ 2 else 0) =
        ∑ D ∈ Ω, ∑ D' ∈ Ω, (if c D D' then N D ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun D' _ => ?_
      simp only [c, eq_comm]
    have hpt : ∀ D D', 2 * (if c D D' then N D * N D' else 0) ≤
        (if c D D' then N D ^ 2 else 0) + (if c D D' then N D' ^ 2 else 0) := by
      intro D D'
      split_ifs
      · nlinarith [sq_nonneg ((N D : ℤ) - N D')]
      · simp
    have := Finset.sum_le_sum fun D (_ : D ∈ Ω) => Finset.sum_le_sum fun D' (_ : D' ∈ Ω) =>
      hpt D D'
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at this
    rw [hsym] at this
    omega
  -- Step 4: Lemma R
  have h4 : ∑ D ∈ Ω, ∑ D' ∈ Ω, (if c D D' then N D ^ 2 else 0) ≤ r ^ d * ∑ D ∈ Ω, N D ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have := card_bval_eq_le (B := 2 * p) (r := r) (by omega) d (bval (2 * p) D)
    have hΩ : Ω = Fintype.piFinset fun _ : Fin d => range (r * (2 * p)) := by
      simp only [Ω, Omega]; congr 2; ext; ring_nf
    rw [hΩ]
    simpa [c, eq_comm] using this
  calc rEnergy r (gadgetNat A) ≤ P.card := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ ≤ _ := h4

/-- `∑_{D ∈ Ω} R_A(D mod p)^2 ≤ (2r)^d E_r(A)`. -/
lemma sum_Omega_gRep_le {r : ℕ} (A : Finset (Fin d → ZMod p)) :
    ∑ D ∈ Omega p d r, gRep r A (fun j => ((D j : ℕ) : ZMod p)) ^ 2 ≤
      (2 * r) ^ d * gEnergy r A := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [gEnergy_eq_sum_sq, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D => (fun j => ((D j : ℕ) : ZMod p)))
    (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_filter.1 hD).2]]
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  -- fibre count
  calc ((Omega p d r).filter fun D => (fun j => ((D j : ℕ) : ZMod p)) = g).card
      ≤ (Fintype.piFinset fun j : Fin d =>
          (range (2 * r * p)).filter fun x => x % p = (g j).val).card := by
        apply Finset.card_le_card
        intro D hD
        simp only [Omega, mem_filter, Fintype.mem_piFinset] at hD
        simp only [Fintype.mem_piFinset, mem_filter]
        intro j
        refine ⟨hD.1 j, ?_⟩
        have := congrFun hD.2 j
        rw [← this, ZMod.val_natCast]
    _ = ∏ j : Fin d, ((range (2 * r * p)).filter fun x => x % p = (g j).val).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin d, 2 * r := Finset.prod_le_prod (fun j _ => card_filter_mod_le hp _)
    _ = (2 * r) ^ d := by simp

/-- **Lemma U2 (energy).** -/
theorem zEnergy_gadget_le {r : ℕ} (hr : 1 ≤ r) (A : Finset (Fin d → ZMod p)) :
    zEnergy ((2 * p) ^ d) r (gadget A) ≤
      2 * r * (r ^ d * (4 ^ (d * r) * ((2 * r) ^ d * gEnergy r A))) := by
  classical
  set M := (2 * p) ^ d
  have hS : ∀ t ∈ gadgetNat A, t ∈ (gadgetNat A : Set ℕ) ∧ t < 2 * M := by
    intro t ht
    refine ⟨ht, ?_⟩
    obtain ⟨tok, -, rfl⟩ := Finset.mem_image.1 ht
    have := phi_lt tok; omega
  have h1 := zEnergy_image_le (m := M) hr (gadgetNat A : Set ℕ) (gadgetNat A) hS
  -- ∑_{n < 2rM} f_r(S)^2 ≤ rEnergy r S
  have h2 : ∑ n ∈ range (2 * r * M), f_r (gadgetNat A : Set ℕ) r n ^ 2 ≤
      rEnergy r (gadgetNat A) := by
    calc _ ≤ ∑ n ∈ range (2 * r * M + 1), f_r (gadgetNat A : Set ℕ) r n ^ 2 :=
          Finset.sum_le_sum_of_subset (range_subset_range.2 (Nat.le_succ _))
      _ ≤ rEnergy r (trunc (gadgetNat A : Set ℕ) (2 * r * M)) := sum_sq_f_r_le_rEnergy _ _ _
      _ ≤ rEnergy r (gadgetNat A) := rEnergy_mono r (fun a ha => by
          rw [mem_trunc] at ha; exact ha.1)
  have h3 := rEnergy_gadgetNat_le hr A
  have h4 : ∑ D ∈ Omega p d r, (NF (r := r) A D).card ^ 2 ≤
      4 ^ (d * r) * ((2 * r) ^ d * gEnergy r A) := by
    calc ∑ D ∈ Omega p d r, (NF (r := r) A D).card ^ 2
        ≤ ∑ D ∈ Omega p d r,
            (gRep r A (fun j => ((D j : ℕ) : ZMod p)) * 2 ^ (d * r)) ^ 2 :=
          Finset.sum_le_sum fun D _ => Nat.pow_le_pow_left (card_NF_le A D) 2
      _ = 4 ^ (d * r) * ∑ D ∈ Omega p d r, gRep r A (fun j => ((D j : ℕ) : ZMod p)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [mul_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      _ ≤ 4 ^ (d * r) * ((2 * r) ^ d * gEnergy r A) :=
          Nat.mul_le_mul_left _ (sum_Omega_gRep_le A)
  calc zEnergy M r (gadget A) ≤ 2 * r * ∑ n ∈ range (2 * r * M),
        f_r (gadgetNat A : Set ℕ) r n ^ 2 := by
        have : gadget A = (gadgetNat A).image (fun t : ℕ => (t : ZMod M)) := rfl
        rw [this]; exact h1
    _ ≤ 2 * r * rEnergy r (gadgetNat A) := Nat.mul_le_mul_left _ h2
    _ ≤ 2 * r * (r ^ d * ∑ D ∈ Omega p d r, (NF (r := r) A D).card ^ 2) :=
        Nat.mul_le_mul_left _ h3
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)

end Gadget

end Erdos1192
