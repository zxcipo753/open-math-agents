import OMAStatements.S_erdos_176

/-!
Unconditionally discharges progression length `k = 1` (since `|f 1| = 1 > c` for `c < 1`),
and splits `2 ≤ k` across even and odd progression lengths with `C = max C₁ C₂`.
-/

namespace OMA.R_erdos_176_R3

/-- Even progression lengths `2 ≤ k`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ C : ℝ, 1 < C ∧
    ∀ k : ℕ, 2 ≤ k → Even k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          c * k ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)|

/-- Odd progression lengths `3 ≤ k`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ C : ℝ, 1 < C ∧
    ∀ k : ℕ, 3 ≤ k → Odd k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          c * k ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)|

theorem main : H1 → H2 → type_of% @OMA.S_erdos_176.main := by
  intro h1 h2 c hc0 hc1
  obtain ⟨C1, hC1, h1'⟩ := h1 c hc0 hc1
  obtain ⟨C2, hC2, h2'⟩ := h2 c hc0 hc1
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro k hk N hN f hf
  by_cases hk1 : k = 1
  · subst hk1
    have h1lt : (1 : ℝ) < (N : ℝ) := by
      have hC : (1 : ℝ) < max C1 C2 := lt_of_lt_of_le hC1 (le_max_left _ _)
      rw [pow_one] at hN
      exact lt_of_lt_of_le hC hN
    have hN1 : 1 ≤ N := by
      by_contra h
      have h0 : N = 0 := by omega
      subst h0
      norm_num at h1lt
    refine ⟨1, 1, le_rfl, le_rfl, by simpa using hN1, ?_⟩
    rcases hf 1 with hpos | hneg
    · simp [hpos]
      linarith
    · simp [hneg]
      linarith
  · rcases Nat.even_or_odd k with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      have hpow : C1 ^ k ≤ (max C1 C2) ^ k :=
        pow_le_pow_left₀ (by linarith) (le_max_left _ _) k
      exact h1' k (by omega) hev N (le_trans hpow hN) f hf
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      have hpow : C2 ^ k ≤ (max C1 C2) ^ k :=
        pow_le_pow_left₀ (by linarith) (le_max_right _ _) k
      exact h2' k (by omega) hodd N (le_trans hpow hN) f hf

end OMA.R_erdos_176_R3
