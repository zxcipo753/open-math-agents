import OMAStatements.S_erdos_181
import Mathlib

/-!
# Parity Split with Unconditional Monotonicity for Hypercube Ramsey Bounds (erdos-181)

Unconditionally proves that `ramseyProperty n M` is monotone in `M` via restriction along
`Fin.castLE`, and reduces `cubeRamseyBound` to separate linear-exponential Ramsey bounds
for even dimensions (`H1`) and odd dimensions (`H2`).
-/

namespace OMA.R_erdos_181_R2

open OMA.S_erdos_181

/-- Linear-in-`2^n` Ramsey upper bound for sufficiently large even dimensions `n`. -/
def H1 : Prop :=
  ∃ C₁ N₁ : ℕ, 0 < C₁ ∧ ∀ n : ℕ, N₁ ≤ n → Even n → ramseyProperty n (C₁ * 2 ^ n)

/-- Linear-in-`2^n` Ramsey upper bound for sufficiently large odd dimensions `n`. -/
def H2 : Prop :=
  ∃ C₂ N₂ : ℕ, 0 < C₂ ∧ ∀ n : ℕ, N₂ ≤ n → Odd n → ramseyProperty n (C₂ * 2 ^ n)

private lemma ramseyProperty_mono {n M M' : ℕ} (hM : ramseyProperty n M) (hle : M ≤ M') :
    ramseyProperty n M' := by
  intro c hsym
  let c' : Fin M → Fin M → Bool := fun i j => c (Fin.castLE hle i) (Fin.castLE hle j)
  have hsym' : ∀ i j : Fin M, c' i j = c' j i := fun i j => hsym _ _
  rcases hM c' hsym' with ⟨f, hfinj, b, hb⟩
  refine ⟨fun x => Fin.castLE hle (f x), (Fin.castLE_injective hle).comp hfinj, b, ?_⟩
  intro x y hxy
  exact hb x y hxy

theorem main : H1 → H2 → type_of% @OMA.S_erdos_181.main := by
  intro h1 h2
  rcases h1 with ⟨C₁, N₁, hC1, hev⟩
  rcases h2 with ⟨C₂, N₂, hC2, hodd⟩
  refine ⟨max C₁ C₂, max N₁ N₂, lt_of_lt_of_le hC1 (le_max_left _ _), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · exact ramseyProperty_mono (hev n (le_trans (le_max_left _ _) hn) he)
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact ramseyProperty_mono (hodd n (le_trans (le_max_right _ _) hn) ho)
      (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_erdos_181_R2
