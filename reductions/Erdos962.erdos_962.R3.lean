import FormalConjectures.ErdosProblems.«962»

/-!
# Even/Odd Parity Split with Vanishing-Error Recombination for Erdős Problem 962 (`R3`)

Splits `Erdos962.erdos_962` into:
- `H1`: Even integers `n = 2 * m` with vanishing error `ε₁ m → 0`.
- `H2`: Odd integers `n = 2 * m + 1` with vanishing error `ε₂ m → 0`.

Recombines unconditionally with `ε n = if n % 2 = 0 then ε₁ (n / 2) else ε₂ (n / 2)`.
-/

namespace OMA.R_Erdos962_erdos_962_R3

open Filter Real Erdos962

/-- Even-index (`n = 2 * m`) regime of Erdős Problem 962. -/
def H1 : Prop :=
  ∃ ε₁ : ℕ → ℝ,
    (∀ δ > 0, ∀ᶠ m in atTop, |ε₁ m| < δ) ∧
    ∀ᶠ m : ℕ in atTop,
      log (k (2 * m) : ℝ) ≤ rpow (log (2 * m : ℕ)) ((1 : ℝ) / 2 + ε₁ m)

/-- Odd-index (`n = 2 * m + 1`) regime of Erdős Problem 962. -/
def H2 : Prop :=
  ∃ ε₂ : ℕ → ℝ,
    (∀ δ > 0, ∀ᶠ m in atTop, |ε₂ m| < δ) ∧
    ∀ᶠ m : ℕ in atTop,
      log (k (2 * m + 1) : ℝ) ≤ rpow (log (2 * m + 1 : ℕ)) ((1 : ℝ) / 2 + ε₂ m)

theorem main : H1 → H2 → type_of% @Erdos962.erdos_962 := by
  rintro ⟨ε₁, hε₁, h1⟩ ⟨ε₂, hε₂, h2⟩
  refine ⟨fun n => if n % 2 = 0 then ε₁ (n / 2) else ε₂ (n / 2), ?_, ?_⟩
  · intro δ hδ
    rcases Filter.eventually_atTop.mp (hε₁ δ hδ) with ⟨M₁, hM₁⟩
    rcases Filter.eventually_atTop.mp (hε₂ δ hδ) with ⟨M₂, hM₂⟩
    rw [Filter.eventually_atTop]
    refine ⟨2 * max M₁ M₂, fun n hn => ?_⟩
    by_cases hev : n % 2 = 0
    · simpa [hev] using hM₁ (n / 2) (by omega)
    · simpa [hev] using hM₂ (n / 2) (by omega)
  · rcases Filter.eventually_atTop.mp h1 with ⟨M₁, hM₁⟩
    rcases Filter.eventually_atTop.mp h2 with ⟨M₂, hM₂⟩
    rw [Filter.eventually_atTop]
    refine ⟨2 * max M₁ M₂, fun n hn => ?_⟩
    by_cases hev : n % 2 = 0
    · have hnm : 2 * (n / 2) = n := by omega
      simp only [if_pos hev]
      simpa [hnm] using hM₁ (n / 2) (by omega)
    · have hnm : 2 * (n / 2) + 1 = n := by omega
      simp only [if_neg hev]
      simpa [hnm] using hM₂ (n / 2) (by omega)

end OMA.R_Erdos962_erdos_962_R3
