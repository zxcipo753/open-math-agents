import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

/-!
# Union-of-Exceptionals Parameter Combination and Modulus-Parity Split (`Even d` vs. `Odd d`) for `Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H1`

Combines separate prime-progression lower bounds on even moduli `d` and odd moduli `d` via:
- `c := min c₁ c₂` (shrinking the modulus threshold `exp(c * log x / log log x)` for `x ≥ 3`,
  where `0 ≤ log x / log log x`);
- `A := max A₁ A₂` (relaxing the multiplicative factor);
- `E := E₁ ∪ E₂` with `B := B₁ + B₂` (merging the two bounded finite exceptional prime sets).

Splits `Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H1` cleanly by modulus parity:
- `H1`: even positive moduli `Even d`;
- `H2`: odd positive moduli `Odd d`.
-/

namespace OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1_H1_R1

open Filter

/-- Prime-progression lower bound for even positive moduli `Even d`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A B : ℕ, ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, E.card ≤ B ∧
    (∀ q ∈ E, q.Prime) ∧ ∀ d : ℕ, 0 < d → Even d →
      (d : ℝ) ≤ Real.exp (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) →
      (∀ q ∈ E, ¬ q ∣ d) →
      (Nat.primesLE x).card ≤ A * d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card

/-- Prime-progression lower bound for odd positive moduli `Odd d`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ A B : ℕ, ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, E.card ≤ B ∧
    (∀ q ∈ E, q.Prime) ∧ ∀ d : ℕ, 0 < d → Odd d →
      (d : ℝ) ≤ Real.exp (c * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) →
      (∀ q ∈ E, ¬ q ∣ d) →
      (Nat.primesLE x).card ≤ A * d.totient * ((Nat.primesLE x).filter (fun p => d ∣ p - 1)).card

theorem main :
    H1 → H2 → OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨c₁, hc₁, A₁, B₁, h₁⟩ ⟨c₂, hc₂, A₂, B₂, h₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max A₁ A₂, B₁ + B₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 16] with x hx1 hx2 hx16
  obtain ⟨E₁, hE₁card, hE₁pr, hE₁⟩ := hx1
  obtain ⟨E₂, hE₂card, hE₂pr, hE₂⟩ := hx2
  have hlogx : 1 < Real.log (x : ℝ) := by
    have h16 : (Real.exp 1 : ℝ) < (x : ℝ) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 3 ≤ x by omega)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (x : ℝ) := Real.log_lt_log (Real.exp_pos 1) h16
  have hloglog : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos hlogx
  have hratio_nn : 0 ≤ Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) :=
    div_nonneg (by linarith) hloglog.le
  refine ⟨E₁ ∪ E₂, (Finset.card_union_le E₁ E₂).trans (Nat.add_le_add hE₁card hE₂card),
    fun q hq => (Finset.mem_union.mp hq).elim (hE₁pr q) (hE₂pr q), fun d hd hdle hndvd => ?_⟩
  rcases Nat.even_or_odd d with hev | hodd
  · have hle1 : (d : ℝ) ≤ Real.exp (c₁ * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      refine hdle.trans (Real.exp_le_exp.mpr ?_)
      have hmul : min c₁ c₂ * (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) ≤
          c₁ * (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hratio_nn
      simpa only [mul_div_assoc] using hmul
    have hnd1 : ∀ q ∈ E₁, ¬ q ∣ d := fun q hq => hndvd q (Finset.mem_union_left E₂ hq)
    exact (hE₁ d hd hev hle1 hnd1).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left A₁ A₂)))
  · have hle2 : (d : ℝ) ≤ Real.exp (c₂ * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      refine hdle.trans (Real.exp_le_exp.mpr ?_)
      have hmul : min c₁ c₂ * (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) ≤
          c₂ * (Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hratio_nn
      simpa only [mul_div_assoc] using hmul
    have hnd2 : ∀ q ∈ E₂, ¬ q ∣ d := fun q hq => hndvd q (Finset.mem_union_right E₁ hq)
    exact (hE₂ d hd hodd hle2 hnd2).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right A₁ A₂)))

end OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1_H1_R1
