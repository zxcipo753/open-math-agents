import OMAStatements.S_arxiv_2206_06942
import Mathlib

namespace OMA.R_arxiv_2206_06942_R1

open OMA.S_arxiv_2206_06942

/-- Planar DAG case: there exists a universal decoder and constant `C` giving `O(log n)`
reachability labels for every finite planar directed acyclic graph. -/
def H1 : Prop :=
  ∃ (C : ℕ) (decode : List Bool → List Bool → Bool),
    ∀ (n : ℕ), 0 < n → ∀ (arcs : Fin n → Fin n → Prop), IsPlanar arcs →
      (∀ u v, Relation.ReflTransGen arcs u v → Relation.ReflTransGen arcs v u → u = v) →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ C * (Nat.log2 n + 1)) ∧
        ∀ u v, decode (label u) (label v) = true ↔ Relation.ReflTransGen arcs u v

/-- Cyclic planar digraph case: there exists a universal decoder and constant `C` giving
`O(log n)` reachability labels for every finite planar digraph containing a nontrivial
strongly connected pair. -/
def H2 : Prop :=
  ∃ (C : ℕ) (decode : List Bool → List Bool → Bool),
    ∀ (n : ℕ), 0 < n → ∀ (arcs : Fin n → Fin n → Prop), IsPlanar arcs →
      (∃ u v, u ≠ v ∧ Relation.ReflTransGen arcs u v ∧ Relation.ReflTransGen arcs v u) →
      ∃ label : Fin n → List Bool,
        (∀ v, (label v).length ≤ C * (Nat.log2 n + 1)) ∧
        ∀ u v, decode (label u) (label v) = true ↔ Relation.ReflTransGen arcs u v

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_06942.main := by
  rintro ⟨C₁, dec₁, h₁⟩ ⟨C₂, dec₂, h₂⟩
  refine ⟨max C₁ C₂ + 1, fun l₁ l₂ => match l₁, l₂ with
      | true :: r₁, true :: r₂ => dec₁ r₁ r₂
      | false :: r₁, false :: r₂ => dec₂ r₁ r₂
      | _, _ => false, ?_⟩
  intro n hn arcs hpl
  by_cases hdag : ∀ u v, Relation.ReflTransGen arcs u v → Relation.ReflTransGen arcs v u → u = v
  · rcases h₁ n hn arcs hpl hdag with ⟨lbl, hlen, hdec⟩
    refine ⟨fun v => true :: lbl v, fun v => ?_, fun u v => hdec u v⟩
    have hv := hlen v
    have hc : C₁ ≤ max C₁ C₂ := le_max_left C₁ C₂
    have hmul : C₁ * (Nat.log2 n + 1) ≤ max C₁ C₂ * (Nat.log2 n + 1) :=
      Nat.mul_le_mul_right _ hc
    simp only [List.length_cons]
    nlinarith
  · push Not at hdag
    rcases hdag with ⟨u₀, v₀, huv, hvu, hne⟩
    rcases h₂ n hn arcs hpl ⟨u₀, v₀, hne, huv, hvu⟩ with ⟨lbl, hlen, hdec⟩
    refine ⟨fun v => false :: lbl v, fun v => ?_, fun u v => hdec u v⟩
    have hv := hlen v
    have hc : C₂ ≤ max C₁ C₂ := le_max_right C₁ C₂
    have hmul : C₂ * (Nat.log2 n + 1) ≤ max C₁ C₂ * (Nat.log2 n + 1) :=
      Nat.mul_le_mul_right _ hc
    simp only [List.length_cons]
    nlinarith

end OMA.R_arxiv_2206_06942_R1
