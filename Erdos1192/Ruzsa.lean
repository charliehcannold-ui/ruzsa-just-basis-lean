module

public import Erdos1192.LiftFp

@[expose] public section

/-!
# Ruzsa's theorem (Erdős #1192 at `r = 2`) via three parabolas

For a prime `p ≥ 5` pick a non-square `ν` with `2ν ≠ 1`, put `c = 2ν − 1` and

  `A_p = {(x, x²)} ∪ {(x, −x²)} ∪ {(x, c x²)} ⊆ (ZMod p)²`.

* `isGBasis_three` : every point of `(ZMod p)²` is a sum of two elements of `A_p`;
* `gEnergy_three_le` : `E₂(A_p) ≤ 333 p²`.

Feeding this into `erdos_at_of_fp` (the `F_p^d → ℕ` lift) gives `ruzsa`, the statement
`erdos_1192.variants.ruzsa` of formal-conjectures.
-/

open Finset Filter Polynomial

namespace Erdos1192

variable {p : ℕ} [Fact p.Prime]

/-- The point `(x, α x²)`. -/
def pt (α x : ZMod p) : Fin 2 → ZMod p := ![x, α * x ^ 2]

/-- The three coefficients `1, −1, c`. -/
def coefs (c : ZMod p) : Fin 3 → ZMod p := ![1, -1, c]

/-- The three-parabola set. -/
def threePar (c : ZMod p) : Finset (Fin 2 → ZMod p) :=
  (univ : Finset (Fin 3 × ZMod p)).image fun q => pt (coefs c q.1) q.2

lemma pt_mem (c : ZMod p) (i : Fin 3) (x : ZMod p) : pt (coefs c i) x ∈ threePar c :=
  mem_image.2 ⟨(i, x), mem_univ _, rfl⟩

lemma two_ne_zero' (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-! ## Coverage -/

theorem isGBasis_three (hp : 5 ≤ p) {ν : ZMod p} (hν : ¬ IsSquare ν) :
    IsGBasis 2 (threePar (2 * ν - 1)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
  intro g
  set s := g 0
  set t := g 1
  have hg : g = ![s, t] := by ext i; fin_cases i <;> rfl
  -- it suffices to give `u, v` in the set with `u + v = g`
  suffices h : ∃ u ∈ threePar (2 * ν - 1), ∃ v ∈ threePar (2 * ν - 1), u + v = g by
    obtain ⟨u, hu, v, hv, huv⟩ := h
    refine ⟨![u, v], fun i => ?_, by simpa [Fin.sum_univ_two] using huv⟩
    fin_cases i <;> simpa
  by_cases hs : s = 0
  · by_cases ht : IsSquare (t / 2)
    · obtain ⟨x, hx⟩ := ht
      refine ⟨pt (coefs _ 0) x, pt_mem _ 0 x, pt (coefs _ 0) (-x), pt_mem _ 0 (-x), ?_⟩
      rw [hg]; ext i; fin_cases i
      · simp [pt, coefs, hs]
      · have : t = 2 * (x * x) := by rw [← hx]; field_simp
        simp [pt, coefs, this]; ring
    · -- `t/2` and `ν` are both non-squares, so `(t/2)/ν` is a square
      have ht0 : t / 2 ≠ 0 := by rintro h; exact ht ⟨0, by rw [h]; ring⟩
      have hq : IsSquare (t / 2 * ν) := by
        rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ht0 hν0), map_mul,
          (quadraticChar_neg_one_iff_not_isSquare).2 ht,
          (quadraticChar_neg_one_iff_not_isSquare).2 hν]
        norm_num
      obtain ⟨y₀, hy⟩ := hq
      set y := y₀ / ν
      refine ⟨pt (coefs _ 2) (-y), pt_mem _ 2 (-y), pt (coefs _ 0) y, pt_mem _ 0 y, ?_⟩
      rw [hg]; ext i; fin_cases i
      · simp [pt, coefs, hs]
      · have : t = 2 * ν * (y * y) := by
          have hy' : t * ν = 2 * (y₀ * y₀) := by rw [← hy]; field_simp
          simp only [y]; field_simp
          first | linear_combination hy' | linear_combination ν * hy' | linear_combination (-1 : ZMod p) * hy' | linear_combination -ν * hy'
        simp [pt, coefs, this]; ring
  · refine ⟨pt (coefs _ 0) ((s + t / s) / 2), pt_mem _ 0 _,
      pt (coefs _ 1) ((s - t / s) / 2), pt_mem _ 1 _, ?_⟩
    rw [hg]; ext i; fin_cases i
    · simp [pt, coefs]; field_simp; ring
    · simp [pt, coefs]; field_simp; ring

/-! ## Energy -/

/-- A nonzero polynomial of degree `≤ 2` has at most two roots. -/
lemma card_quad_roots_le {a b c : ZMod p} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (univ.filter fun x : ZMod p => a * x ^ 2 + b * x + c = 0).card ≤ 2 := by
  set Q : (ZMod p)[X] := C a * X ^ 2 + C b * X + C c
  have hQ : Q ≠ 0 := by
    intro hQ
    have h2 := congrArg (fun P => P.coeff 2) hQ
    have h1 := congrArg (fun P => P.coeff 1) hQ
    have h0 := congrArg (fun P => P.coeff 0) hQ
    simp [Q, coeff_X, coeff_C] at h2 h1 h0
    rcases h with h | h | h <;> contradiction
  calc (univ.filter fun x : ZMod p => a * x ^ 2 + b * x + c = 0).card
      ≤ Q.roots.toFinset.card := by
        refine card_le_card fun x hx => ?_
        rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
        simpa [Q] using (mem_filter.1 hx).2
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ 2 := natDegree_quadratic_le

/-- Representations are injected into (index of first summand, index of second, abscissa). -/
lemma gRep_le_sols (c : ZMod p) (g : Fin 2 → ZMod p) :
    gRep 2 (threePar c) g ≤
      ((univ : Finset (Fin 3 × Fin 3 × ZMod p)).filter fun q =>
        coefs c q.1 * q.2.2 ^ 2 + coefs c q.2.1 * (g 0 - q.2.2) ^ 2 = g 1).card := by
  classical
  -- choose an index for each element of the set
  have hidx : ∀ u ∈ threePar c, ∃ i : Fin 3, u = pt (coefs c i) (u 0) := by
    intro u hu
    obtain ⟨⟨i, x⟩, -, rfl⟩ := mem_image.1 hu
    exact ⟨i, by simp [pt]⟩
  let idx : (Fin 2 → ZMod p) → Fin 3 := fun u =>
    if h : u ∈ threePar c then (hidx u h).choose else 0
  have hidx' : ∀ u ∈ threePar c, u = pt (coefs c (idx u)) (u 0) := by
    intro u hu; simp only [idx, hu, dite_true]; exact (hidx u hu).choose_spec
  refine card_le_card_of_injOn (fun a => (idx (a 0), idx (a 1), a 0 0)) ?_ ?_
  · intro a ha
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha
    obtain ⟨hA, hsum⟩ := ha
    rw [Fin.sum_univ_two] at hsum
    have e0 := hidx' _ (hA 0)
    have e1 := hidx' _ (hA 1)
    have hx1 : a 1 0 = g 0 - a 0 0 := by rw [← hsum]; simp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    have := congrFun hsum 1
    rw [Pi.add_apply, e0, e1] at this
    simpa [pt, hx1] using this
  · intro a ha b hb hab
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h0, -, hx⟩ := hab
    have ea : a 0 = b 0 := by
      rw [hidx' _ (ha.1 0), hidx' _ (hb.1 0), h0, hx]
    have eb : a 1 = b 1 := by
      have h1 := ha.2; have h2 := hb.2
      rw [Fin.sum_univ_two] at h1 h2
      calc a 1 = g - a 0 := by rw [← h1]; abel
        _ = g - b 0 := by rw [ea]
        _ = b 1 := by rw [← h2]; abel
    ext i j; fin_cases i
    · exact congrFun ea j
    · exact congrFun eb j

lemma coefs_ne_zero (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) (i : Fin 3) : coefs c i ≠ 0 := by
  fin_cases i <;> simp [coefs, hc]

/-- For `g ≠ 0`, at most `18` representations. -/
lemma gRep_le_18 (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) {g : Fin 2 → ZMod p} (hg : g ≠ 0) :
    gRep 2 (threePar c) g ≤ 18 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp
  refine (gRep_le_sols c g).trans ?_
  set P : Fin 3 × Fin 3 × ZMod p → Prop := fun q =>
    coefs c q.1 * q.2.2 ^ 2 + coefs c q.2.1 * (g 0 - q.2.2) ^ 2 = g 1
  -- fibre over each index pair has at most two points
  have hfib : ∀ ij : Fin 3 × Fin 3,
      ((univ.filter P).filter fun q => (q.1, q.2.1) = ij).card ≤ 2 := by
    rintro ⟨i, j⟩
    set α := coefs c i
    set β := coefs c j
    have hβ : β ≠ 0 := coefs_ne_zero hp hc j
    have hcoef : α + β ≠ 0 ∨ -(2 * β * g 0) ≠ 0 ∨ β * g 0 ^ 2 - g 1 ≠ 0 := by
      by_cases hab : α + β = 0
      · right
        by_cases hs : g 0 = 0
        · right
          have ht : g 1 ≠ 0 := by
            intro ht; apply hg; ext k; fin_cases k
            · exact hs
            · exact ht
          simpa [hs] using ht
        · left; simp [h2, hβ, hs]
      · left; exact hab
    calc ((univ.filter P).filter fun q => (q.1, q.2.1) = (i, j)).card
        ≤ (univ.filter fun x : ZMod p =>
            (α + β) * x ^ 2 + (-(2 * β * g 0)) * x + (β * g 0 ^ 2 - g 1) = 0).card := by
          refine card_le_card_of_injOn (fun q => q.2.2) ?_ ?_
          · intro q hq
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
              Prod.mk.injEq, P] at hq ⊢
            obtain ⟨hq, rfl, rfl⟩ := hq
            linear_combination hq
          · intro q hq q' hq' (h : q.2.2 = q'.2.2)
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
              Prod.mk.injEq] at hq hq'
            obtain ⟨-, h1, h2⟩ := hq
            obtain ⟨-, h1', h2'⟩ := hq'
            ext <;> simp_all
      _ ≤ 2 := card_quad_roots_le hcoef
  rw [card_eq_sum_card_fiberwise (f := fun q => (q.1, q.2.1)) (t := univ)
    (fun _ _ => mem_univ _)]
  calc ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)),
        ((univ.filter P).filter fun q => (q.1, q.2.1) = ij).card
      ≤ ∑ _ij ∈ (univ : Finset (Fin 3 × Fin 3)), 2 := sum_le_sum fun ij _ => hfib ij
    _ = 18 := by simp

/-- Every representation count is at most `|A|`. -/
lemma gRep_le_card (A : Finset (Fin 2 → ZMod p)) (g : Fin 2 → ZMod p) :
    gRep 2 A g ≤ A.card := by
  refine card_le_card_of_injOn (fun a => a 0) ?_ ?_
  · intro a ha
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha
    exact ha.1 0
  · intro a ha b hb (hab : a 0 = b 0)
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha hb
    have : a 1 = b 1 := by
      have h1 := ha.2; have h2 := hb.2
      rw [Fin.sum_univ_two] at h1 h2
      calc a 1 = g - a 0 := by rw [← h1]; abel
        _ = g - b 0 := by rw [hab]
        _ = b 1 := by rw [← h2]; abel
    funext i; fin_cases i
    · exact hab
    · exact this

lemma card_threePar_le (c : ZMod p) : (threePar c).card ≤ 3 * p := by
  calc (threePar c).card ≤ (univ : Finset (Fin 3 × ZMod p)).card := card_image_le
    _ = 3 * p := by simp [ZMod.card]

theorem gEnergy_three_le (hp : 5 ≤ p) {c : ZMod p} (hc : c ≠ 0) :
    gEnergy 2 (threePar c) ≤ 333 * p ^ 2 := by
  classical
  rw [gEnergy_eq_sum_sq, ← add_sum_erase _ _ (mem_univ (0 : Fin 2 → ZMod p))]
  have hz : gRep 2 (threePar c) 0 ^ 2 ≤ 9 * p ^ 2 := by
    calc gRep 2 (threePar c) 0 ^ 2 ≤ (3 * p) ^ 2 :=
          Nat.pow_le_pow_left ((gRep_le_card _ _).trans (card_threePar_le c)) 2
      _ = 9 * p ^ 2 := by ring
  have hrest : ∑ g ∈ univ.erase (0 : Fin 2 → ZMod p), gRep 2 (threePar c) g ^ 2
      ≤ 324 * p ^ 2 := by
    calc ∑ g ∈ univ.erase (0 : Fin 2 → ZMod p), gRep 2 (threePar c) g ^ 2
        ≤ ∑ _g ∈ univ.erase (0 : Fin 2 → ZMod p), 18 ^ 2 := by
          refine sum_le_sum fun g hg => Nat.pow_le_pow_left ?_ 2
          exact gRep_le_18 hp hc (ne_of_mem_erase hg)
      _ ≤ ∑ _g : Fin 2 → ZMod p, 18 ^ 2 := sum_le_sum_of_subset (erase_subset _ _)
      _ = 324 * p ^ 2 := by simp [ZMod.card]; ring
  omega

/-! ## Ruzsa's theorem -/

theorem ruzsa :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  refine erdos_at_of_fp (r := 2) (d := 2) (by norm_num) (by norm_num) 333 5 ?_
  intro p hp hp5
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; intro h; omega
  obtain ⟨ν₀, hν₀⟩ := FiniteField.exists_nonsquare hc
  -- make sure `2ν ≠ 1`: replace `ν₀` by `4ν₀` if necessary
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' hp5
  have h4 : (4 : ZMod p) ≠ 1 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by
      have : (4 : ZMod p) - 1 = 0 := sub_eq_zero.2 h
      push_cast; linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; omega
  obtain ⟨ν, hν, h2ν⟩ : ∃ ν : ZMod p, ¬ IsSquare ν ∧ 2 * ν - 1 ≠ 0 := by
    by_cases h : 2 * ν₀ - 1 = 0
    · refine ⟨4 * ν₀, ?_, ?_⟩
      · rintro ⟨y, hy⟩
        apply hν₀
        refine ⟨y / 2, ?_⟩
        field_simp
        linear_combination hy
      · intro h'
        apply h4
        have : 2 * ν₀ = 1 := sub_eq_zero.1 h
        linear_combination h' - 4 * this
    · exact ⟨ν₀, hν₀, h⟩
  exact ⟨_, isGBasis_three hp5 hν, gEnergy_three_le hp5 h2ν⟩

end Erdos1192
