import OMAStatements.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences

/-!
# Bounded (`Ibragimov 1962`) vs. Unbounded `L²` Split for `wp-ibragimov-iosifescu-conjecture-for-mixing-sequences`

Splits the Ibragimov–Iosifescu `φ`-mixing central limit theorem conjecture cleanly into:
- `H1`: bounded strictly stationary `φ`-mixing sequences (`∃ M : ℝ, ∀ ω, |X 0 ω| ≤ M`, the
  classical case proved by Ibragimov);
- `H2`: unbounded `L²` strictly stationary `φ`-mixing sequences (`∀ M : ℝ, ∃ ω, M < |X 0 ω|`,
  the open core).
-/

namespace OMA.R_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences_R1

open MeasureTheory ProbabilityTheory Filter
open OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences

/-- Bounded strictly stationary `φ`-mixing sequences (`∃ M, ∀ ω, |X 0 ω| ≤ M`). -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    (∀ j, Measurable (X j)) → StrictlyStationary P X → PhiMixing P X → MemLp (X 0) 2 P →
    (∃ M : ℝ, ∀ ω : Ω, |X 0 ω| ≤ M) →
    Tendsto (fun n => variance (S X n) P) atTop atTop →
      ∀ x : ℝ, Tendsto (fun n =>
        (P {ω | (S X n ω - P[S X n]) / Real.sqrt (variance (S X n) P) ≤ x}).toReal) atTop
        (nhds (cdf (gaussianReal 0 1) x))

/-- Unbounded `L²` strictly stationary `φ`-mixing sequences (`∀ M, ∃ ω, M < |X 0 ω|`). -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
    (∀ j, Measurable (X j)) → StrictlyStationary P X → PhiMixing P X → MemLp (X 0) 2 P →
    (∀ M : ℝ, ∃ ω : Ω, M < |X 0 ω|) →
    Tendsto (fun n => variance (S X n) P) atTop atTop →
      ∀ x : ℝ, Tendsto (fun n =>
        (P {ω | (S X n ω - P[S X n]) / Real.sqrt (variance (S X n) P) ≤ x}).toReal) atTop
        (nhds (cdf (gaussianReal 0 1) x))

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences.main := by
  intro hbdd hunbdd Ω _ P _ X hmeas hstat hphi hmem hvar x
  by_cases hb : ∃ M : ℝ, ∀ ω : Ω, |X 0 ω| ≤ M
  · exact hbdd Ω P X hmeas hstat hphi hmem hb hvar x
  · have hu : ∀ M : ℝ, ∃ ω : Ω, M < |X 0 ω| := by
      intro M
      by_contra hnot
      exact hb ⟨M, fun ω => not_lt.mp fun hlt => hnot ⟨ω, hlt⟩⟩
    exact hunbdd Ω P X hmeas hstat hphi hmem hu hvar x

end OMA.R_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences_R1
