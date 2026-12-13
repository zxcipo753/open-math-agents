import OMAStatements.S_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem

namespace OMA.R_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem_R1

open Set OMA.S_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem
open scoped ContDiff

/-- Four-dimensional spherical Bernstein counterexample (`n = 4`, Hsiang's non-equatorial minimal
embedded `3`-sphere in `S^4`). -/
def H1 : Prop :=
  ∃ F : Space 4 → Space 5, ContDiff ℝ ∞ F ∧
    MapsTo F (unitSphere 4) (unitSphere 5) ∧ InjOn F (unitSphere 4) ∧
    HasZeroMeanCurvature F ∧ ¬ IsEquator (F '' unitSphere 4)

/-- Six-dimensional spherical Bernstein counterexample (`n = 6`, Hsiang's non-equatorial minimal
embedded `5`-sphere in `S^6`). -/
def H2 : Prop :=
  ∃ F : Space 6 → Space 7, ContDiff ℝ ∞ F ∧
    MapsTo F (unitSphere 6) (unitSphere 7) ∧ InjOn F (unitSphere 6) ∧
    HasZeroMeanCurvature F ∧ ¬ IsEquator (F '' unitSphere 6)

/-- Higher even-dimensional spherical Bernstein counterexamples (`8 ≤ n`, `Even n`, Tomter's
general even-dimensional construction). -/
def H3 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n →
    ∃ F : Space n → Space (n + 1), ContDiff ℝ ∞ F ∧
      MapsTo F (unitSphere n) (unitSphere (n + 1)) ∧ InjOn F (unitSphere n) ∧
      HasZeroMeanCurvature F ∧ ¬ IsEquator (F '' unitSphere n)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem.main := by
  intro h4 h6 h8 n hn4 hev
  by_cases h_eq4 : n = 4
  · subst h_eq4; exact h4
  by_cases h_eq6 : n = 6
  · subst h_eq6; exact h6
  rcases hev with ⟨k, hk⟩
  exact h8 n (by omega) ⟨k, hk⟩

end OMA.R_wp_spherical_bernstein_s_problem_a_generalization_of_bernstein_s_problem_R1
