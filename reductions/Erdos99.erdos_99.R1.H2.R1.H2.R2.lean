import OMAReductions.R_Erdos99_erdos_99_R1_H2_R1

/-!
# Diameter-Graph Structural Split (Incident Diameter V vs. Pairwise Disjoint Diameter Matching) for `Erdos99.erdos_99.R1.H2.R1.H2`

Given a triangle-free, unit-separated, jammed `n`-point configuration `A ⊂ ℝ²` with at least two
distinct unordered diameter pairs `{p, q} ≠ {x, y}`, unconditionally proves that `diam A > 0`
(so every diameter pair has distinct endpoints) and splits cleanly by the incidence structure of
the diameter graph of `A`:
- `H1`: two distinct diameter segments share an endpoint (`∃ v a b ∈ A, a ≠ b ∧ dist v a = diam A ∧ dist v b = diam A`),
  forming an isosceles diameter V-configuration;
- `H2`: all diameter segments are pairwise vertex-disjoint (`∀ p q x y ∈ A`, distinct unordered
  diameter pairs have `{p, q} ∩ {x, y} = ∅`), forming a matching of at least two disjoint
  diameter segments.
-/

namespace OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R2

open Filter Metric
open scoped InnerProductSpace

/-- Configurations whose diameter graph has a vertex of degree at least 2 (two distinct
diameter segments sharing an endpoint `v`). -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∃ v ∈ A, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      dist v a = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist v b = diam (A : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

/-- Configurations whose diameter graph is a matching of at least two pairwise vertex-disjoint
diameter segments (no two distinct diameter segments share an endpoint). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∀ v ∈ A, ∀ a ∈ A, ∀ b ∈ A,
      dist v a = diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
      dist v b = diam (A : Set (EuclideanSpace ℝ (Fin 2))) → a = b) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ x ∈ A, ∃ y ∈ A,
      p ≠ q ∧ x ≠ y ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧
      dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2)))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R1_H2_R1.H2 := by
  intro hinc hdisj
  filter_upwards [hinc, hdisj] with n h1 h2
  intro A hcard hsep hunit hcap hjam htri htwo
  by_cases hV : ∃ v ∈ A, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      dist v a = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist v b = diam (A : Set (EuclideanSpace ℝ (Fin 2)))
  · exact h1 A hcard hsep hunit hcap hjam htri hV
  · have huniq : ∀ v ∈ A, ∀ a ∈ A, ∀ b ∈ A,
        dist v a = diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
        dist v b = diam (A : Set (EuclideanSpace ℝ (Fin 2))) → a = b := by
      intro v hv a ha b hb hva hvb
      by_contra hab
      exact hV ⟨v, hv, a, ha, b, hb, hab, hva, hvb⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := hunit
    have hdiam_pos : 0 < diam (A : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hle : dist u₁ u₂ ≤ diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
        Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hu₁ hu₂
      linarith
    obtain ⟨p, hp, q, hq, x, hx, y, hy, hpq, hxy, hnot⟩ := htwo
    have hp_ne_q : p ≠ q := by
      rintro rfl
      rw [dist_self] at hpq
      linarith
    have hx_ne_y : x ≠ y := by
      rintro rfl
      rw [dist_self] at hxy
      linarith
    have hp_ne_x : p ≠ x := by
      rintro rfl
      have hqy : q = y := huniq p hp q hq y hy hpq hxy
      exact hnot (Or.inl ⟨rfl, hqy.symm⟩)
    have hp_ne_y : p ≠ y := by
      rintro rfl
      have hqx : q = x := huniq p hp q hq x hx hpq (by rwa [dist_comm])
      exact hnot (Or.inr ⟨hqx.symm, rfl⟩)
    have hq_ne_x : q ≠ x := by
      rintro rfl
      have hpy : p = y := huniq q hq p hp y hy (by rwa [dist_comm]) hxy
      exact hnot (Or.inr ⟨rfl, hpy.symm⟩)
    have hq_ne_y : q ≠ y := by
      rintro rfl
      have hpx : p = x := huniq q hq p hp x hx (by rwa [dist_comm]) (by rwa [dist_comm])
      exact hnot (Or.inl ⟨hpx.symm, rfl⟩)
    exact h2 A hcard hsep ⟨u₁, hu₁, u₂, hu₂, hu12⟩ hcap hjam htri huniq
      ⟨p, hp, q, hq, x, hx, y, hy, hp_ne_q, hx_ne_y, hp_ne_x, hp_ne_y, hq_ne_x, hq_ne_y, hpq, hxy⟩

end OMA.R_Erdos99_erdos_99_R1_H2_R1_H2_R2
