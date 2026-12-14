import FormalConjectures.ErdosProblems.«1206»

/-!
# Even-vs-Odd Scale Split of Erdos Problem 1206 (Part i)

Splits the existence of linear-size Sidon subsets of `{1^3, ..., N^3}` into even cutoffs `N`
and odd cutoffs `N`, combining the density constants via `min`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R4

open Filter

/-- Linear-size Sidon subsets of cubes for even `N`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N → ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

/-- Linear-size Sidon subsets of cubes for odd `N`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Odd N → ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.i := by
  intro h1 h2
  rcases h1 with ⟨c₁, hc₁, hev⟩
  rcases h2 with ⟨c₂, hc₂, hodd⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [hev, hodd] with N hN1 hN2
  rcases Nat.even_or_odd N with he | ho
  · rcases hN1 he with ⟨S, hsub, hsid, hcard⟩
    refine ⟨S, hsub, hsid, le_trans ?_ hcard⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
  · rcases hN2 ho with ⟨S, hsub, hsid, hcard⟩
    refine ⟨S, hsub, hsid, le_trans ?_ hcard⟩
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)

end OMA.R_Erdos1206_erdos_1206_parts_i_R4
