import OMAStatements.S_arxiv_2504_12293
import Mathlib

/-!
# Sign-Splitting of Exceptional Bigeodesic Times via Hausdorff Dimension (arxiv-2504.12293)

Decomposes `exceptionalTimes input` into nonpositive times (`≤ 0`) and positive times (`> 0`)
and combines almost-sure zero Hausdorff dimension on each half-line via `dimH_union`.
-/

namespace OMA.R_arxiv_2504_12293_R2

open MeasureTheory OMA.S_arxiv_2504_12293

/-- Almost-sure zero Hausdorff dimension of nonpositive exceptional times. -/
def H1 : Prop :=
  ∀ᵐ input ∂law, dimH (exceptionalTimes input ∩ Set.Iic 0) = 0

/-- Almost-sure zero Hausdorff dimension of positive exceptional times. -/
def H2 : Prop :=
  ∀ᵐ input ∂law, dimH (exceptionalTimes input ∩ Set.Ioi 0) = 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_12293.main := by
  intro h1 h2
  filter_upwards [h1, h2] with input hle hgt
  have hunion : exceptionalTimes input =
      (exceptionalTimes input ∩ Set.Iic 0) ∪ (exceptionalTimes input ∩ Set.Ioi 0) := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro ht
      rcases le_or_gt t 0 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  rw [hunion, dimH_union, hle, hgt, max_self]

end OMA.R_arxiv_2504_12293_R2
