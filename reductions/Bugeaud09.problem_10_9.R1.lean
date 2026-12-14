import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_9

/-! A residue-frequency criterion for escape from the lower half interval. -/

namespace OMA.R_Bugeaud09_problem_10_9_R1

/-- Odd iterates occupy more than two fifths of arbitrarily long prefixes. -/
def H1 : Prop := ∀ a : ℕ → ℤ, 0 < a 0 ∧ (∀ n, 2 * a (n + 1) = 3 * a n + a n % 2) → ∀ B : ℕ, ∃ N ≥ B,
    2 * N < 5 * ((Finset.range N).filter fun i => a i % 2 = 1).card

/-- The residue one modulo four eventually occupies at most a third. -/
def H2 : Prop := ∀ a : ℕ → ℤ, 0 < a 0 ∧ (∀ n, 2 * a (n + 1) = 3 * a n + a n % 2) → ∃ B : ℕ, ∀ N ≥ B,
    3 * ((Finset.range N).filter fun i => a i % 4 = 1).card ≤ N

lemma carry (u v : ℝ) (hv : v = u * (3 / 2))
    (hu : Int.fract u < 1 / 2) (hw : Int.fract v < 1 / 2) :
    2 * ⌊v⌋ = 3 * ⌊u⌋ + ⌊u⌋ % 2 := by
  have h := Int.floor_le u
  have g := Int.floor_le v
  unfold Int.fract at hu hw
  have l : 3 * ⌊u⌋ < 2 * ⌊v⌋ + 1 := by
    exact_mod_cast (show 3 * (⌊u⌋ : ℝ) < 2 * (⌊v⌋ : ℝ) + 1 by linarith)
  have r : 2 * ⌊v⌋ < 3 * ⌊u⌋ + 2 := by
    exact_mod_cast (show 2 * (⌊v⌋ : ℝ) < 3 * (⌊u⌋ : ℝ) + 2 by linarith)
  omega

theorem main : H1 → H2 → type_of% @Bugeaud09.problem_10_9 := by
  intro h₁ h₂ x hx
  obtain ⟨hp, hf⟩ := hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / x) (show (1 : ℝ) < 3 / 2 by norm_num)
  let y (n : ℕ) := x * (3 / 2) ^ (k + 1 + n)
  let a (n : ℕ) := ⌊y n⌋
  have step (n : ℕ) : y (n + 1) = y n * (3 / 2) := by
    simp only [y, ← Nat.add_assoc, pow_succ, mul_assoc]
  have small (n : ℕ) : Int.fract (y n) < 1 / 2 := hf _ (by omega)
  have orb : 0 < a 0 ∧ (∀ n, 2 * a (n + 1) = 3 * a n + a n % 2) := by
    refine ⟨?_, fun n => carry _ _ (step n) (small n) (small _)⟩
    have h := (div_lt_iff₀ hp).mp hk
    have hy : (1 : ℝ) ≤ y 0 := by
      simp only [y, Nat.add_zero, pow_succ]
      nlinarith
    exact Int.floor_pos.mpr hy
  have residue (n : ℕ) : a n % 2 = 1 ↔ a n % 4 = 1 := by
    have h := orb.2 n
    have g := orb.2 (n + 1)
    have bound : 4 * a (n + 1 + 1) < 9 * a n + 5 := by
      have p := small n
      unfold Int.fract at p
      have q := Int.floor_le (y (n + 1 + 1))
      change (a (n + 1 + 1) : ℝ) ≤ _ at q
      change y n - (a n : ℝ) < _ at p
      rw [step, step] at q
      exact_mod_cast (show 4 * (a (n + 1 + 1) : ℝ) < 9 * (a n : ℝ) + 5 by linarith)
    omega
  obtain ⟨B, hb⟩ := h₂ a orb
  obtain ⟨N, hN, hodd⟩ := h₁ a orb B
  have he : ((Finset.range N).filter fun i => a i % 2 = 1) =
      ((Finset.range N).filter fun i => a i % 4 = 1) :=
    Finset.filter_congr fun i _ => residue i
  rw [he] at hodd
  have := hb N hN
  omega

end OMA.R_Bugeaud09_problem_10_9_R1
