import FormalConjectures.ErdosProblems.«1159»

/-!
Splits finite projective planes by the residue of the point count modulo `4`
(`|P| ≡ 1 [MOD 4]` vs `|P| ≢ 1 [MOD 4]`) and recombines the uniform upper bounds
via `max C₁ C₂`.
-/

namespace OMA.R_Erdos1159_erdos_1159_R3

open Configuration

/-- Finite projective planes whose point count satisfies `|P| ≡ 1 [MOD 4]`. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 < C ∧
    ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L],
      Fintype.card P % 4 = 1 →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

/-- Finite projective planes whose point count satisfies `|P| ≢ 1 [MOD 4]`. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 < C ∧
    ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L],
      Fintype.card P % 4 ≠ 1 →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

theorem main : H1 → H2 → type_of% @Erdos1159.erdos_1159 := by
  intro h1 h2
  obtain ⟨C1, hC1, h1'⟩ := h1
  obtain ⟨C2, hC2, h2'⟩ := h2
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro P L instM instFP instFL instPP
  let _ := instM
  let _ := instFP
  let _ := instFL
  let _ := instPP
  by_cases hmod : Fintype.card P % 4 = 1
  · obtain ⟨S, hS⟩ := h1' P L hmod
    exact ⟨S, fun l => ⟨(hS l).1, le_trans (hS l).2 (le_max_left _ _)⟩⟩
  · obtain ⟨S, hS⟩ := h2' P L hmod
    exact ⟨S, fun l => ⟨(hS l).1, le_trans (hS l).2 (le_max_right _ _)⟩⟩

end OMA.R_Erdos1159_erdos_1159_R3
