import OMAStatements.S_arxiv_2603_18802

/-!
Reduction R2 for `arxiv-2603.18802`.

Decouples the classification of simplest cubic fields `L m` (`m ≥ -1`) with class number `1`:
* `H1`: completeness — `classNumber (L m) = 1` forces `m` to lie in the 26-element list;
* `H2`: verification — every `m` in the 26-element list has `classNumber (L m) = 1`.
-/

namespace OMA.R_arxiv_2603_18802_R2

open Polynomial OMA.S_arxiv_2603_18802

/-- Every `m ≥ -1` with `classNumber (L m) = 1` belongs to the 26-element list. -/
def H1 : Prop :=
  ∀ m : ℤ, -1 ≤ m → NumberField.classNumber (L m) = 1 →
    m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
      2389, 7837, 12745, 263135, 506370} : Finset ℤ)

/-- Every `m` in the 26-element list has `classNumber (L m) = 1`. -/
def H2 : Prop :=
  ∀ m : ℤ, -1 ≤ m →
    m ∈ ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911, 1259, 1283, 1598,
      2389, 7837, 12745, 263135, 506370} : Finset ℤ) →
    NumberField.classNumber (L m) = 1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_18802.main := by
  intro h1 h2 m hm
  exact ⟨h1 m hm, h2 m hm⟩

end OMA.R_arxiv_2603_18802_R2
