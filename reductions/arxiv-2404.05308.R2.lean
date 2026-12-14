import OMAStatements.S_arxiv_2404_05308
import Mathlib

/-!
# Wrapping-Number-2 Simplification and Higher-Wrapping Split of Twisted Crossing Asymptotics (arxiv-2404.05308)

Evaluates the limiting slope `w * (w - 1) = 2` directly for `wrappingNumber K = 2` in `main`
and separates higher wrapping numbers `3 ≤ wrappingNumber K`.
-/

namespace OMA.R_arxiv_2404_05308_R2

open Filter OMA.S_arxiv_2404_05308
open scoped Topology

/-- Wrapping number 2 (`wrappingNumber K = 2`): asymptotic crossing slope equals `2`. -/
def H1 : Prop :=
  ∀ K : Knot, IsSmoothKnot K → (∀ z : Circle, K z ∈ axisComplement) →
    wrappingNumber K = 2 →
    Tendsto (fun n : ℕ ↦ (crossingNumber (twist n ∘ K) : ℝ) / (n : ℝ)) atTop (𝓝 (2 : ℝ))

/-- Higher wrapping numbers (`3 ≤ wrappingNumber K`). -/
def H2 : Prop :=
  ∀ K : Knot, IsSmoothKnot K → (∀ z : Circle, K z ∈ axisComplement) →
    3 ≤ wrappingNumber K →
    Tendsto (fun n : ℕ ↦ (crossingNumber (twist n ∘ K) : ℝ) / (n : ℝ)) atTop
      (𝓝 ((wrappingNumber K : ℝ) * ((wrappingNumber K : ℝ) - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_05308.main := by
  intro h1 h2 K hsm hax hw
  by_cases hw2 : wrappingNumber K = 2
  · have hval : (wrappingNumber K : ℝ) * ((wrappingNumber K : ℝ) - 1) = 2 := by
      rw [hw2]; norm_num
    rw [hval]
    exact h1 K hsm hax hw2
  · exact h2 K hsm hax (by omega)

end OMA.R_arxiv_2404_05308_R2
