module

public import Erdos1192.Gadget

@[expose] public section

/-!
# Lifting from `F_p^d` to ℕ (Prop. U of `notes/probabilistic/lifting.md`)

`erdos_at_of_fp`: fix `r ≥ 1`, `d ≥ 1`. If for all primes `p ≥ p₀` there is a basis `A ⊆ F_p^d`
of order `r` with `E_r(A) ≤ C p^d`, then the conclusion of Erdős #1192 holds at `r`.

Proof: choose primes `q_{k+1} ∈ (2q_k, 4q_k]` (Bertrand), transfer each `A_{q_k}` to a basis of
`ℤ_{(2q_k)^d}` with the carry-bit gadget (`gadget_isZBasis`, `zEnergy_gadget_le`) and apply the
cyclic lifting lemma `lift` with `K = 4^d`.
-/

open Finset Filter Asymptotics

namespace Erdos1192

/-- A prime in `(n, 2n]` (Bertrand), or `2` if `n = 0`. -/
noncomputable def bertrand (n : ℕ) : ℕ :=
  if h : n ≠ 0 then Classical.choose (Nat.exists_prime_lt_and_le_two_mul n h) else 2

lemma bertrand_spec {n : ℕ} (h : n ≠ 0) :
    (bertrand n).Prime ∧ n < bertrand n ∧ bertrand n ≤ 2 * n := by
  simp only [bertrand, h, ne_eq, not_false_eq_true, dite_true]
  exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul n h)

/-- The prime sequence `q_0 = q₀`, `q_{k+1} ∈ (2 q_k, 4 q_k]`. -/
noncomputable def primeSeq (q₀ : ℕ) : ℕ → ℕ
  | 0 => q₀
  | k + 1 => bertrand (2 * primeSeq q₀ k)

lemma primeSeq_spec {q₀ : ℕ} (hq₀ : q₀.Prime) :
    ∀ k, (primeSeq q₀ k).Prime ∧ q₀ ≤ primeSeq q₀ k := by
  intro k
  induction k with
  | zero => exact ⟨hq₀, le_rfl⟩
  | succ k ih =>
    have hne : 2 * primeSeq q₀ k ≠ 0 := by have := ih.1.pos; omega
    obtain ⟨h1, h2, -⟩ := bertrand_spec hne
    exact ⟨h1, by simp only [primeSeq]; omega⟩

lemma primeSeq_succ {q₀ : ℕ} (hq₀ : q₀.Prime) (k : ℕ) :
    2 * primeSeq q₀ k < primeSeq q₀ (k + 1) ∧ primeSeq q₀ (k + 1) ≤ 4 * primeSeq q₀ k := by
  have hne : 2 * primeSeq q₀ k ≠ 0 := by have := (primeSeq_spec hq₀ k).1.pos; omega
  obtain ⟨-, h2, h3⟩ := bertrand_spec hne
  simp only [primeSeq]
  omega

/-- **Lift from `F_p^d`.** -/
theorem erdos_at_of_fp {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (C p₀ : ℕ)
    (h : ∀ p, p.Prime → p₀ ≤ p →
      ∃ A : Finset (Fin d → ZMod p), IsGBasis r A ∧ gEnergy r A ≤ C * p ^ d) :
    ∃ A : Set ℕ,
      (∀ᶠ n in atTop, f_r A r n > 0) ∧
      (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
        (fun (x : ℕ) ↦ (x : ℝ)) := by
  classical
  obtain ⟨q₀, hq₀le, hq₀⟩ := Nat.exists_infinite_primes p₀
  set q := primeSeq q₀
  have hqP : ∀ k, (q k).Prime := fun k => (primeSeq_spec hq₀ k).1
  have hqge : ∀ k, p₀ ≤ q k := fun k => hq₀le.trans (primeSeq_spec hq₀ k).2
  set K' := 2 * r * (r ^ d * (4 ^ (d * r) * ((2 * r) ^ d)))
  refine lift hr (K' * C) (4 ^ d) (fun k => (2 * q k) ^ d) ?_ ?_ ?_ ?_
  · exact Nat.one_le_pow _ _ (by have := (hqP 0).pos; omega)
  · intro k
    have h1 : 2 * q k < q (k + 1) := (primeSeq_succ hq₀ k).1
    calc 2 * (2 * q k) ^ d ≤ 2 ^ d * (2 * q k) ^ d :=
          Nat.mul_le_mul_right _ (by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd)
      _ = (2 * (2 * q k)) ^ d := (mul_pow 2 (2 * q k) d).symm
      _ ≤ (2 * q (k + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
  · intro k
    have h2 : q (k + 1) ≤ 4 * q k := (primeSeq_succ hq₀ k).2
    calc (2 * q (k + 1)) ^ d ≤ (4 * (2 * q k)) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 4 ^ d * (2 * q k) ^ d := mul_pow 4 (2 * q k) d
  · intro k
    have : NeZero (q k) := ⟨(hqP k).ne_zero⟩
    obtain ⟨A, hA, hE⟩ := h (q k) (hqP k) (hqge k)
    refine ⟨gadget A, gadget_isZBasis hr hA, ?_⟩
    calc zEnergy ((2 * q k) ^ d) r (gadget A) ≤ K' * gEnergy r A := by
          have := zEnergy_gadget_le hr A
          simp only [K']
          calc _ ≤ _ := this
            _ = _ := by ring
      _ ≤ K' * (C * q k ^ d) := Nat.mul_le_mul_left _ hE
      _ ≤ K' * (C * (2 * q k) ^ d) := by
          gcongr; omega
      _ = K' * C * (2 * q k) ^ d := by ring

end Erdos1192
