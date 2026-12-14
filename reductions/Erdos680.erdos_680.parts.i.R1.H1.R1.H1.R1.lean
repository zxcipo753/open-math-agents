import OMAReductions.R_Erdos680_erdos_680_parts_i_R1_H1_R1

/-!
# Exact CRT Collapse (`n ≡ 1 (mod 30)`) and Mod-60 Split (`n ≡ 1` vs. `n ≡ 31 (mod 60)`) for `Erdos680.erdos_680.parts.i.R1.H1.R1.H1`

Combines `n % 6 = 1` and `5 ∣ n + 4` unconditionally into `n % 30 = 1`, splitting
`OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1.H1` cleanly modulo `60`:
- `H1`: `n % 60 = 1`;
- `H2`: `n % 60 = 31`.
-/

namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1_H1_R1

open Filter

/-- Short composite shifts when `n ≡ 1 (mod 60)`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 60 = 1 →
    ∀ q : ℕ, n < q → q.Prime →
      (∀ r : ℕ, n < r → r < q → ¬ r.Prime) → q ≤ (q - n) ^ 2 + 1 →
      ∃ k : ℕ, 6 ≤ k ∧ k % 2 = 0 ∧ k % 6 ≠ 2 ∧ k ^ 4 < n ∧ n + k < q ∧
        (n + k).Coprime (Nat.factorial (k ^ 2 + 1))

/-- Short composite shifts when `n ≡ 31 (mod 60)`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 60 = 31 →
    ∀ q : ℕ, n < q → q.Prime →
      (∀ r : ℕ, n < r → r < q → ¬ r.Prime) → q ≤ (q - n) ^ 2 + 1 →
      ∃ k : ℕ, 6 ≤ k ∧ k % 2 = 0 ∧ k % 6 ≠ 2 ∧ k ^ 4 < n ∧ n + k < q ∧
        (n + k).Coprime (Nat.factorial (k ^ 2 + 1))

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1.H1 := by
  intro h1 h31
  filter_upwards [h1, h31] with n hn1 hn31 hmod6 h5 q hq hqp hmin hgap
  obtain ⟨m, hm⟩ := h5
  have hmod60 : n % 60 = 1 ∨ n % 60 = 31 := by omega
  rcases hmod60 with hm1 | hm31
  · exact hn1 hm1 q hq hqp hmin hgap
  · exact hn31 hm31 q hq hqp hmin hgap

end OMA.R_Erdos680_erdos_680_parts_i_R1_H1_R1_H1_R1
