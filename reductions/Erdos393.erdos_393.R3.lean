import FormalConjectures.ErdosProblems.«393»

/-!
# Even-vs-Odd Subsequence Split of Erdos Problem 393

Splits divergence `Erdos393.f n → ∞` into the even subsequence `n = 2m` and the odd
subsequence `n = 2m + 1`.
-/

namespace OMA.R_Erdos393_erdos_393_R3

open Filter Erdos393

/-- Divergence along even factorials `(2 * m)!`. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => f (2 * m)) atTop atTop

/-- Divergence along odd factorials `(2 * m + 1)!`. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => f (2 * m + 1)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [tendsto_atTop] at h1 h2 ⊢
  intro b
  have hb1 := h1 b
  have hb2 := h2 b
  rw [Filter.eventually_atTop] at hb1 hb2
  rcases hb1 with ⟨M₁, hM₁⟩
  rcases hb2 with ⟨M₂, hM₂⟩
  rw [Filter.eventually_atTop]
  refine ⟨2 * max M₁ M₂ + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm]
    exact hM₁ m (by omega)
  · exact hM₂ m (by omega)

end OMA.R_Erdos393_erdos_393_R3
