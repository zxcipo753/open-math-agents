import OMAStatements.S_arxiv_2610_27437

namespace OMA.R_arxiv_2610_27437_R2

open OMA.S_arxiv_2610_27437

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 0 →
    ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 1 →
    ∀ (X : Type) [MetricSpace X] [SimplyConnectedSpace X],
      ∀ p : X → Configuration n, Function.Surjective p → IsCoveringMap p →
        (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
          ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, dist (p y) (p z) = dist y z) →
        HasLengthMetric X → HasNonpositiveCurvature (UniformSpace.Completion X)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_27437.main := by
  intro hev hodd n hn X _ _ p hsurj hcov hloc hlen
  by_cases hp : n % 2 = 0
  · exact hev n hn hp X p hsurj hcov hloc hlen
  · exact hodd n hn (by omega) X p hsurj hcov hloc hlen

end OMA.R_arxiv_2610_27437_R2
