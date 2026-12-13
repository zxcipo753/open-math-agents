import OMAReductions.R_Green52_green_52_R1

/-!
# Zero-Dimension Discharge and Complement-Size Threshold Split (`K = 4` vs. `K ≥ 5`) for `Green52.green_52.R1.H2`

Unconditionally discharges `n = 0` for every complement size `K ≥ 4`: since `A + S = Set.univ`,
`A` is nonempty (`a ∈ A`), so `a + a ∈ A + A`, and on the subsingleton space `𝔽₂ 0` the full
affine subspace `⊤` satisfies `(⊤ : Set (𝔽₂ 0)) ⊆ A + A` with `0 ≤ finrank + c K`.

Splits the positive-dimension (`1 ≤ n`) open regime `4 ≤ K` cleanly at the first open threshold:
- `H1`: exact complement size `K = 4` (existence of an absolute codimension bound `C : ℕ`);
- `H2`: larger complement sizes `5 ≤ K` (existence of a codimension bound `c : ℕ → ℕ`).
-/

namespace OMA.R_Green52_green_52_R1_H2_R1

open scoped Pointwise

/-- Exact complement size `K = 4` in positive dimension `1 ≤ n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    1 ≤ n → S.card = 4 → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + C

/-- Larger complement sizes `5 ≤ K` in positive dimension `1 ≤ n`. -/
def H2 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    1 ≤ n → 5 ≤ K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + c K

theorem main : H1 → H2 → OMA.R_Green52_green_52_R1.H2 := by
  rintro ⟨C, hC⟩ ⟨c, hc⟩
  refine ⟨fun K => if K = 4 then C else c K, fun n K A S hK hcard hcov => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hmem : (0 : 𝔽₂ 0) ∈ A + (S : Set (𝔽₂ 0)) := by
      rw [hcov]
      trivial
    rcases Set.mem_add.mp hmem with ⟨a, ha, _, _, _⟩
    refine ⟨⊤, ?_, Nat.zero_le _⟩
    intro x _
    have hx : x = a + a := Subsingleton.elim x (a + a)
    rw [hx]
    exact Set.add_mem_add ha ha
  · by_cases hK4 : K = 4
    · subst hK4
      simp only [↓reduceIte]
      exact hC n A S (by omega) hcard hcov
    · simp only [hK4, ↓reduceIte]
      exact hc n K A S (by omega) (by omega) hcard hcov

end OMA.R_Green52_green_52_R1_H2_R1
