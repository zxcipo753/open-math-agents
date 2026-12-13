import OMAStatements.S_wp_newman_s_conjecture

/-!
# Trivial Modulus Discharge (`m = 1`) and Prime vs. Composite Modulus Split for Newman's Partition Conjecture (`R2`)

Unconditionally proves `m = 1` (where every `n` satisfies `p(n) % 1 = 0 = r`), and splits `2 ≤ m`
into prime moduli `m.Prime` (`H1`) and composite moduli `¬ m.Prime` (`H2`).
-/

namespace OMA.R_wp_newman_s_conjecture_R2

/-- Prime-modulus Newman partition conjecture (`m.Prime`, `r < m`). -/
def H1 : Prop :=
  ∀ m r : ℕ, m.Prime → r < m →
    {n : ℕ | Fintype.card (Nat.Partition n) % m = r}.Infinite

/-- Composite-modulus Newman partition conjecture (`2 ≤ m`, `¬ m.Prime`, `r < m`). -/
def H2 : Prop :=
  ∀ m r : ℕ, 2 ≤ m → ¬ m.Prime → r < m →
    {n : ℕ | Fintype.card (Nat.Partition n) % m = r}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_wp_newman_s_conjecture.main := by
  intro h1 h2 m r hm hr
  by_cases hm1 : m = 1
  · subst hm1
    have hr0 : r = 0 := by omega
    subst hr0
    have huniv : {n : ℕ | Fintype.card (Nat.Partition n) % 1 = 0} = Set.univ := by
      ext n; simp [Nat.mod_one]
    rw [huniv]
    exact Set.infinite_univ
  · by_cases hmp : m.Prime
    · exact h1 m r hmp hr
    · exact h2 m r (by omega) hmp hr

end OMA.R_wp_newman_s_conjecture_R2
