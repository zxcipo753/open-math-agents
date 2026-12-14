import OMAReductions.R_Erdos734_erdos_734_R2

/-!
# Order-Parity Split (`Even n` vs. `Odd n`) for `Erdos734.erdos_734.R2.H2`

Using monotonicity of the block-size-multiplicity bound `({e ∈ H | e.card = t}.card)^2 ≤ C * n`
in `C` (combining constants via `max C₁ C₂`), splits the pairwise balanced design existence core
`Erdos734.erdos_734.R2.H2` cleanly by the parity of `n`:
- `H1`: even orders `Even n`;
- `H2`: odd orders `Odd n`.
-/

namespace OMA.R_Erdos734_erdos_734_R2_H2_R2

open Filter

/-- Pairwise balanced design multiplicity bound on even orders `Even n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n

/-- Pairwise balanced design multiplicity bound on odd orders `Odd n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n

theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R2.H2 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn1 hn2
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨H, hPBD, hlt, hbound⟩ := hn1 hev
    exact ⟨H, hPBD, hlt, fun t => le_trans (hbound t) (Nat.mul_le_mul_right n (le_max_left C₁ C₂))⟩
  · obtain ⟨H, hPBD, hlt, hbound⟩ := hn2 hodd
    exact ⟨H, hPBD, hlt, fun t => le_trans (hbound t) (Nat.mul_le_mul_right n (le_max_right C₁ C₂))⟩

end OMA.R_Erdos734_erdos_734_R2_H2_R2
