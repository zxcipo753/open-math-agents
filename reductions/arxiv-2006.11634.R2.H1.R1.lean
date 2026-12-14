import OMAReductions.R_arxiv_2006_11634_R2

namespace OMA.R_arxiv_2006_11634_R2_H1_R1

/-- The rounded integer dynamics must visit a multiple of four. -/
def H1 : Prop :=
  ∀ a : ℕ → ℤ, 0 < a 0 → (∀ i, a (i+1) = (3 * a i + 1) / 2) →
    ∃ i, a i % 4 = 0

/-- The complementary obstruction under reflection about minus one half. -/
def H2 : Prop :=
  ∀ a : ℕ → ℤ, 0 < a 0 → (∀ i, a (i+1) = (3 * a i + 1) / 2) →
    ∃ i, a i % 4 = 3

/-- Two consecutive even integer parts would multiply the fractional
part by nine quarters without a carry. -/
lemma obstruction (x : ℕ → ℝ) (hx : ∀ i, x (i+1) = 3 / 2 * x i)
    (hf : ∀ i, 1/2 ≤ Int.fract (x i)) (i : ℕ) :
    ⌊x (i+1)⌋ = (3 * ⌊x i⌋ + 1) / 2 ∧ ⌊x i⌋ % 4 ≠ 0 := by
  have lo (j : ℕ) : (⌊x j⌋ : ℝ) + 1/2 ≤ x j := by
    have h := hf j
    rw [Int.fract] at h
    linarith
  have hi (j : ℕ) := Int.lt_floor_add_one (x j)
  have step (j : ℕ) : ⌊x (j+1)⌋ = (3 * ⌊x j⌋ + 1) / 2 := by
    have l : 3 * ⌊x j⌋ - 1 < 2 * ⌊x (j+1)⌋ := by
      exact_mod_cast (show 3 * (⌊x j⌋ : ℝ) - 1 < 2 * (⌊x (j+1)⌋ : ℝ) by
        linarith [lo j, hi (j+1), hx j])
    have u : 2 * ⌊x (j+1)⌋ < 3 * ⌊x j⌋ + 2 := by
      exact_mod_cast (show 2 * (⌊x (j+1)⌋ : ℝ) < 3 * (⌊x j⌋ : ℝ) + 2 by
        linarith [hi j, lo (j+1), hx j])
    omega
  refine ⟨step i, fun bad => ?_⟩
  have eq : 4 * ⌊x (i+1+1)⌋ = 9 * ⌊x i⌋ := by
    have := step i
    have := step (i+1)
    omega
  have er : 4 * (⌊x (i+1+1)⌋ : ℝ) = 9 * (⌊x i⌋ : ℝ) := by exact_mod_cast eq
  linarith [lo i, hi (i+1+1), hx i, hx (i+1)]

theorem main : H1 → H2 → OMA.R_arxiv_2006_11634_R2.H1 := by
  intro zero three y
  by_contra! h
  let x := fun i : ℕ => (3/2 : ℝ)^i * y
  have hx (i : ℕ) : x (i+1) = 3/2 * x i := by simp only [x, pow_succ]; ring
  have facts := obstruction x hx h
  have neg (i : ℕ) : ⌊x i⌋ < 0 := by
    by_contra! hn
    have hp : 0 < ⌊x i⌋ := by have := (facts i).2; omega
    obtain ⟨j,hj⟩ := zero (fun k => ⌊x (i+k)⌋) (by simpa) (fun k => (facts (i+k)).1)
    exact (facts (i+j)).2 hj
  have hy : y < 0 := by
    simpa [x] using (Int.floor_lt.mp (neg 0))
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / (-y)) (show (1 : ℝ) < 3/2 by norm_num)
  have small : x i < -1 := by
    unfold x
    linarith [(div_lt_iff₀ (neg_pos.mpr hy)).mp hi]
  have low : ⌊x i⌋ < -1 := by
    exact Int.floor_lt.mpr (by simpa using small)
  obtain ⟨j,hj⟩ := three (fun k => -1 - ⌊x (i+k)⌋) (by simp only [Nat.add_zero]; omega)
    (fun k => by
      rw [← Nat.add_assoc, (facts (i+k)).1]
      omega)
  have := (facts (i+j)).2
  omega

end OMA.R_arxiv_2006_11634_R2_H1_R1
