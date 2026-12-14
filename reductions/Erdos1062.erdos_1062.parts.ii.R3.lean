import FormalConjectures.ErdosProblems.«1062»

/-!
# Cauchy-Completeness and Irrationality Split of Erdos Problem 1062 (Part ii)

Separates convergence of `f n / n` (via Cauchy completeness of `ℝ`) from non-rationality of
its limit (no rational number can be the limit of `f n / n`).
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R3

open Filter
open scoped Topology

/-- The normalized sequence `n ↦ (f n : ℝ) / n` is a Cauchy sequence in `ℝ`. -/
def H1 : Prop :=
  CauchySeq (fun n : ℕ => (Erdos1062.f n : ℝ) / (n : ℝ))

/-- No rational number `q : ℚ` is the limit of `(f n : ℝ) / n` as `n → ∞`. -/
def H2 : Prop :=
  ∀ q : ℚ, ¬ Tendsto (fun n : ℕ => (Erdos1062.f n : ℝ) / (n : ℝ)) atTop (𝓝 (q : ℝ))

theorem main : H1 → H2 → type_of% @Erdos1062.erdos_1062.parts.ii := by
  intro h1 h2
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨l, hl, ?_⟩
  rintro ⟨q, hq⟩
  exact h2 q (hq ▸ hl)

end OMA.R_Erdos1062_erdos_1062_parts_ii_R3
