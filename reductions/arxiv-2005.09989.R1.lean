import OMAStatements.S_arxiv_2005_09989
import Mathlib

namespace OMA.R_arxiv_2005_09989_R1

open Set OMA.S_arxiv_2005_09989
open scoped NNReal

/-- Bounded-domain full-impulse regime (`Bornology.IsBounded P.D ∧ P.K = Set.univ`):
viscosity solutions of the terminal-constrained impulse-control equation are unique. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Data E), Admissible P → Bornology.IsBounded P.D → P.K = Set.univ →
      ∀ V U, IsSolution P V → IsSolution P U → EqOn V U P.timeSpace

/-- Cone-domain regime (`IsCone P.D`): viscosity solutions of the terminal-constrained
impulse-control equation are unique. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Data E), Admissible P → IsCone P.D →
      ∀ V U, IsSolution P V → IsSolution P U → EqOn V U P.timeSpace

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2005_09989.main := by
  intro h1 h2 E _ _ _ P hadm V U hV hU
  have hgeom : (Bornology.IsBounded P.D ∧ P.K = Set.univ) ∨ IsCone P.D :=
    hadm.2.2.2.2.2.2.2.2.2.1
  rcases hgeom with ⟨hbdd, huniv⟩ | hcone
  · exact h1 E P hadm hbdd huniv V U hV hU
  · exact h2 E P hadm hcone V U hV hU

end OMA.R_arxiv_2005_09989_R1
