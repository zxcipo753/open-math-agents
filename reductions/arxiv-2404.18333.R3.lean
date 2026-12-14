import OMAStatements.S_arxiv_2404_18333

namespace OMA.R_arxiv_2404_18333_R3

open OMA.S_arxiv_2404_18333
open MeasureTheory Set
open scoped ContDiff NNReal Topology

def H1 : Prop :=
  ∀ Ω : Set (Space 2), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field 2) (D : Gradient 2),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin 2, ∃ w : Space 2 → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w

def H2 : Prop :=
  ∀ Ω : Set (Space 3), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field 3) (D : Gradient 3),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin 3, ∃ w : Space 3 → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_18333.main := by
  intro hd2 hd3 d hd
  rcases hd with rfl | rfl
  · exact hd2
  · exact hd3

end OMA.R_arxiv_2404_18333_R3
