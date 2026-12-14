import OMAReductions.R_Erdos680_erdos_680_parts_i_R1_H2_R1

/-!
# Prime Shift Discharge (`n + 10` Composite) and Mod-60 Split (`n ≡ 3` vs. `n ≡ 33 (mod 60)`) for `Erdos680.erdos_680.parts.i.R1.H2.R1.H1`

For every `n ≥ 100`, if `n + 10` is prime then `k = 10` immediately gives
`(n + 10).minFac = n + 10 > 10 ^ 2 + 1 = 101`. Discharging `(n + 10).Prime` unconditionally splits
`OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1.H1` cleanly modulo `60`:
- `H1`: `n % 60 = 3` with `n + 4`, `n + 8`, `n + 10` composite;
- `H2`: `n % 60 = 33` with `n + 4`, `n + 8`, `n + 10` composite.
-/

namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1_H1_R1

open Filter

/-- Residue class `n ≡ 3 (mod 60)` with shifts `4, 8, 10` composite. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 60 = 3 → ¬ (n + 4).Prime → ¬ (n + 8).Prime → ¬ (n + 10).Prime →
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

/-- Residue class `n ≡ 33 (mod 60)` with shifts `4, 8, 10` composite. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 60 = 33 → ¬ (n + 4).Prime → ¬ (n + 8).Prime → ¬ (n + 10).Prime →
    ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1.H1 := by
  intro h3 h33
  filter_upwards [h3, h33, eventually_ge_atTop 100] with n hn3 hn33 hn100 hmod hc4 hc8
  by_cases hp10 : (n + 10).Prime
  · exact ⟨10, by decide, by rw [hp10.minFac_eq]; omega⟩
  · have hmod60 : n % 60 = 3 ∨ n % 60 = 33 := by omega
    rcases hmod60 with hm3 | hm33
    · exact hn3 hm3 hc4 hc8 hp10
    · exact hn33 hm33 hc4 hc8 hp10

end OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1_H1_R1
