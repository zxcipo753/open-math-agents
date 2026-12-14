import OMAStatements.S_arxiv_2511_01424
import Mathlib

/-!
# Nearest-Neighbor vs Spread-Out and Dimension-7 Split (arxiv-2511.01424)

Splits the high-dimensional critical percolation capacity and incipient two-point limit
conjecture into the nearest-neighbor regime (`radius = 1`), spread-out models right above
the upper critical dimension (`d = 7, 1 < radius`), and higher-dimensional spread-out models
(`8 ≤ d, 1 < radius`).
-/

namespace OMA.R_arxiv_2511_01424_R2

open Filter Topology OMA.S_arxiv_2511_01424

/-- Nearest-neighbor regime (`radius = 1`, `d > 6`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 < d →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d 1 →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint 1 p z * euclideanNorm z ^ ((d : ℝ) - 2))
          (atInfinity d) (𝓝 a)) →
      ∃ (pCapacity : Finset (Lattice d) → ℝ) (incipientTwoPoint : Lattice d → ℝ),
        (∀ A, Tendsto (capacityRatio 1 p A) (atInfinity d) (𝓝 (pCapacity A))) ∧
        (∀ z, Tendsto (conditionalTwoPoint 1 p z)
          (atInfinity d) (𝓝 (incipientTwoPoint z))) ∧
        ∀ A B : Finset (Lattice d),
          Tendsto
            (fun z => (pCapacity A + pCapacity B -
                pCapacity (A ∪ B.image (fun b => z + b))) / incipientTwoPoint z)
            (atInfinity d) (𝓝 (pCapacity A * pCapacity B))

/-- Spread-out regime in dimension `d = 7` (`1 < radius`). -/
def H2 : Prop :=
  ∀ (radius : ℝ), 1 < radius →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter 7 radius →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((7 : ℝ) - 2))
          (atInfinity 7) (𝓝 a)) →
      ∃ (pCapacity : Finset (Lattice 7) → ℝ) (incipientTwoPoint : Lattice 7 → ℝ),
        (∀ A, Tendsto (capacityRatio radius p A) (atInfinity 7) (𝓝 (pCapacity A))) ∧
        (∀ z, Tendsto (conditionalTwoPoint radius p z)
          (atInfinity 7) (𝓝 (incipientTwoPoint z))) ∧
        ∀ A B : Finset (Lattice 7),
          Tendsto
            (fun z => (pCapacity A + pCapacity B -
                pCapacity (A ∪ B.image (fun b => z + b))) / incipientTwoPoint z)
            (atInfinity 7) (𝓝 (pCapacity A * pCapacity B))

/-- Spread-out regime in dimensions `8 ≤ d` (`1 < radius`). -/
def H3 : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ (radius : ℝ), 1 < radius →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d radius →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((d : ℝ) - 2))
          (atInfinity d) (𝓝 a)) →
      ∃ (pCapacity : Finset (Lattice d) → ℝ) (incipientTwoPoint : Lattice d → ℝ),
        (∀ A, Tendsto (capacityRatio radius p A) (atInfinity d) (𝓝 (pCapacity A))) ∧
        (∀ z, Tendsto (conditionalTwoPoint radius p z)
          (atInfinity d) (𝓝 (incipientTwoPoint z))) ∧
        ∀ A B : Finset (Lattice d),
          Tendsto
            (fun z => (pCapacity A + pCapacity B -
                pCapacity (A ∪ B.image (fun b => z + b))) / incipientTwoPoint z)
            (atInfinity d) (𝓝 (pCapacity A * pCapacity B))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_01424.main := by
  intro h1 h2 h3 d hd radius hrad p hp htwo
  rcases eq_or_lt_of_le hrad with rfl | hgt
  · exact h1 d hd p hp htwo
  · by_cases hd7 : d = 7
    · subst hd7
      exact h2 radius hgt p hp htwo
    · exact h3 d (by omega) radius hgt p hp htwo

end OMA.R_arxiv_2511_01424_R2
