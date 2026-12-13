import FormalConjectures.Wikipedia.SierpinskiNumber

/-!
# Membership and Uniqueness-Below-271129 Split for the Extended Sierpiński Problem (`R3`)

Reduces `SierpinskiNumber.extended_sierpinski_problem` (`IsLeast {k | IsSierpinskiNumber k ∧ ∃ k' < k, IsSierpinskiNumber k'} 271129`) to:
- `H1`: both `78557` and `271129` are Sierpiński numbers,
- `H2`: `78557` is the unique Sierpiński number strictly below `271129`.
-/

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R3

/-- Both `78557` and `271129` are Sierpiński numbers. -/
def H1 : Prop :=
  (78557 : ℕ).IsSierpinskiNumber ∧ (271129 : ℕ).IsSierpinskiNumber

/-- Every Sierpiński number strictly smaller than `271129` equals `78557`. -/
def H2 : Prop :=
  ∀ k : ℕ, k < 271129 → k.IsSierpinskiNumber → k = 78557

theorem main : H1 → H2 → type_of% @SierpinskiNumber.extended_sierpinski_problem := by
  rintro ⟨h78, h271⟩ huniq
  refine ⟨⟨h271, 78557, h78, by decide⟩, fun k hk => ?_⟩
  rcases hk with ⟨hk_sierp, k', hk'_sierp, hk'_lt⟩
  by_contra hnot
  have hk_lt : k < 271129 := Nat.lt_of_not_ge hnot
  have hk_eq : k = 78557 := huniq k hk_lt hk_sierp
  have hk'_eq : k' = 78557 := huniq k' (lt_trans hk'_lt hk_lt) hk'_sierp
  omega

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R3
