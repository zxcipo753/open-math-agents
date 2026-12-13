import OMAReductions.R_wp_unfriendly_partition_conjecture_R1_H2_R1

/-!
# Bipartite Discharge and Pure Infinite-Degree vs. Mixed-Degree Split for the Unfriendly Partition Conjecture (`R1.H2.R1.H2`)

Unconditionally discharges every bipartite countable graph (`G.Colorable 2`) from
`wp-unfriendly-partition-conjecture.R1.H2.R1.H2`: a proper 2-coloring `c : G.Coloring (Fin 2)`
induces `f v := decide (c v = 0)` for which every vertex has zero same-color neighbors
(`#{w // G.Adj v w ∧ f w = f v} = 0`), immediately giving an unfriendly 2-partition.

Splits the remaining non-bipartite countable graphs with infinitely many infinite-degree vertices into:
- `H1`: graphs in which every vertex has infinite degree (`∀ v : V, (G.neighborSet v).Infinite`);
- `H2`: mixed-degree graphs having both infinitely many infinite-degree vertices and at least one
  vertex of finite degree (`∃ v : V, (G.neighborSet v).Finite`).
-/

namespace OMA.R_wp_unfriendly_partition_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_unfriendly_partition_conjecture SimpleGraph

private lemma unfriendly_of_bipartite {V : Type} (G : SimpleGraph V) (hbip : G.Colorable 2) :
    ∃ f : V → Bool, IsUnfriendlyPartition G f := by
  obtain ⟨c⟩ := hbip
  let f : V → Bool := fun v => decide (c v = 0)
  refine ⟨f, fun v => ?_⟩
  have hempty : IsEmpty {w : V // G.Adj v w ∧ f w = f v} := by
    refine ⟨fun ⟨w, hadj, heq⟩ => ?_⟩
    have hneq : c v ≠ c w := c.valid hadj
    have hltv := (c v).isLt
    have hltw := (c w).isLt
    have h1 : (c w = 0) ↔ (c v = 0) := by
      simpa [f] using heq
    have hveq : (c v).val = (c w).val := by
      by_cases hv0 : c v = 0
      · have hw0 : c w = 0 := h1.mpr hv0
        rw [hv0, hw0]
      · have hw0 : c w ≠ 0 := fun h => hv0 (h1.mp h)
        have hv1 : (c v).val = 1 := by
          have : (c v).val ≠ 0 := fun h => hv0 (Fin.ext h)
          omega
        have hw1 : (c w).val = 1 := by
          have : (c w).val ≠ 0 := fun h => hw0 (Fin.ext h)
          omega
        omega
    exact hneq (Fin.ext hveq)
  rw [Cardinal.mk_eq_zero]
  exact bot_le

/-- Pure infinite-degree non-bipartite countable graphs (`∀ v, (G.neighborSet v).Infinite`). -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    ({v : V | (G.neighborSet v).Infinite} : Set V).Infinite →
    (∀ v : V, (G.neighborSet v).Infinite) →
      ∃ f : V → Bool, IsUnfriendlyPartition G f

/-- Mixed-degree non-bipartite countable graphs (infinitely many infinite-degree vertices and at
least one finite-degree vertex). -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    ¬ G.Colorable 2 →
    ({v : V | (G.neighborSet v).Infinite} : Set V).Infinite →
    (∃ v : V, (G.neighborSet v).Finite) →
      ∃ f : V → Bool, IsUnfriendlyPartition G f

theorem main :
    H1 → H2 → OMA.R_wp_unfriendly_partition_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hinf
  by_cases hbip : G.Colorable 2
  · exact unfriendly_of_bipartite G hbip
  · by_cases hall : ∀ v : V, (G.neighborSet v).Infinite
    · exact h1 V G hbip hinf hall
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      exact h2 V G hbip hinf ⟨v, hv⟩

end OMA.R_wp_unfriendly_partition_conjecture_R1_H2_R1_H2_R1
