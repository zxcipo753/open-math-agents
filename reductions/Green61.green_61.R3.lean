import FormalConjectures.GreensOpenProblems.«61»

/-!
# Unconditional `n ≤ |A|^2` Counting Bound, `n = 1` Discharge, and Parity Split for Green 61 (`R3`)

Unconditionally proves:
1. Whenever `(Finset.Icc 1 n).image (· ^ 2) ⊆ A + A`, we have `n ≤ A.card * A.card`.
2. For `n = 1`, `1 ≤ A.card`, so `(1 : ℝ) ^ (1 - f 1) = 1 ≤ A.card` holds automatically for any `f`.
3. For every `n ≥ 2`, `2 ≤ A.card` holds unconditionally.

Splits `n ≥ 2` into even `n = 2 * k` (`H1`) and odd `n = 2 * k + 1` (`H2`), carrying the proven
lower bounds `2 ≤ A.card` and `n ≤ A.card * A.card`, and recombines `f₁, f₂ → 0` into `f → 0`.
-/

namespace OMA.R_Green61_green_61_R3

open scoped Pointwise Topology
open Filter

private lemma card_sq_ge_of_squares_subset {n : ℕ} {A : Finset ℕ}
    (hsub : (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A) : n ≤ A.card * A.card := by
  have hinj : Function.Injective (fun x : ℕ => x ^ 2) := Nat.pow_left_injective (by norm_num)
  have hcard_sq : ((Finset.Icc 1 n).image (· ^ 2)).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hAA : A + A ⊆ (A ×ˢ A).image (fun p => p.1 + p.2) := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  calc
    n = ((Finset.Icc 1 n).image (· ^ 2)).card := hcard_sq.symm
    _ ≤ (A + A).card := Finset.card_le_card hsub
    _ ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card := Finset.card_le_card hAA
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = A.card * A.card := Finset.card_product A A

/-- Even `n = 2 * k` (`k ≥ 1`) branch of Green's Problem 61 with proven cardinality bounds. -/
def H1 : Prop :=
  ∃ f₁ : ℕ → ℝ, Tendsto f₁ atTop (𝓝 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (A : Finset ℕ),
      (Finset.Icc 1 (2 * k)).image (· ^ 2) ⊆ A + A →
      2 ≤ A.card → 2 * k ≤ A.card * A.card →
        ((2 * k : ℕ) : ℝ) ^ (1 - f₁ k) ≤ A.card

/-- Odd `n = 2 * k + 1` (`k ≥ 1`) branch of Green's Problem 61 with proven cardinality bounds. -/
def H2 : Prop :=
  ∃ f₂ : ℕ → ℝ, Tendsto f₂ atTop (𝓝 0) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (A : Finset ℕ),
      (Finset.Icc 1 (2 * k + 1)).image (· ^ 2) ⊆ A + A →
      2 ≤ A.card → 2 * k + 1 ≤ A.card * A.card →
        ((2 * k + 1 : ℕ) : ℝ) ^ (1 - f₂ k) ≤ A.card

theorem main : H1 → H2 → type_of% @Green61.green_61 := by
  rintro ⟨f₁, hf₁, h1⟩ ⟨f₂, hf₂, h2⟩
  refine ⟨fun n => if n % 2 = 0 then f₁ (n / 2) else f₂ (n / 2), ?_, ?_⟩
  · rw [Metric.tendsto_atTop] at hf₁ hf₂ ⊢
    intro ε hε
    rcases hf₁ ε hε with ⟨N₁, hN₁⟩
    rcases hf₂ ε hε with ⟨N₂, hN₂⟩
    refine ⟨2 * max N₁ N₂, fun n hn => ?_⟩
    have hdiv1 : N₁ ≤ n / 2 := by omega
    have hdiv2 : N₂ ≤ n / 2 := by omega
    by_cases hev : n % 2 = 0
    · simpa [hev] using hN₁ (n / 2) hdiv1
    · simpa [hev] using hN₂ (n / 2) hdiv2
  · intro n hn A hsub
    have hsq : n ≤ A.card * A.card := card_sq_ge_of_squares_subset hsub
    by_cases hn1 : n = 1
    · subst hn1
      have hA1 : 1 ≤ A.card := by nlinarith
      simp only [Nat.cast_one, Real.one_rpow]
      exact_mod_cast hA1
    · have hn2 : 2 ≤ n := by omega
      have hA2 : 2 ≤ A.card := by nlinarith
      by_cases hev : n % 2 = 0
      · have hk : 1 ≤ n / 2 := by omega
        have hnk : 2 * (n / 2) = n := by omega
        simp only [if_pos hev]
        simpa [hnk] using h1 (n / 2) hk A (by rwa [hnk]) hA2 (by rwa [hnk])
      · have hk : 1 ≤ n / 2 := by omega
        have hnk : 2 * (n / 2) + 1 = n := by omega
        simp only [if_neg hev]
        simpa [hnk] using h2 (n / 2) hk A (by rwa [hnk]) hA2 (by rwa [hnk])

end OMA.R_Green61_green_61_R3
