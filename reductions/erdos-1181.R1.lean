import OMAStatements.S_erdos_1181

/-!
# Reduction for Erdős Problem 1181

We unconditionally prove that for any prime `p`, non-divisibility of the block product
`∏ i ∈ Icc 1 k, (n + i)` is equivalent to `∀ i ∈ Icc 1 k, ¬ p ∣ (n + i)` (avoiding all
residue classes `-1, …, -k (mod p)`). We then split the asymptotic threshold by the
parity of `n`:
* `H1`: even `n`,
* `H2`: odd `n`.
-/

namespace OMA.R_erdos_1181_R1

open Filter

private lemma not_dvd_prod_of_forall {p n k : ℕ} (hp : p.Prime)
    (h : ∀ i ∈ Finset.Icc 1 k, ¬ p ∣ (n + i)) :
    ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  intro hdvd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  exact h i hi hpi

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 - c) * Real.log n ^ 2 ∧
      ∀ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, ¬ p ∣ (n + i)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 - c) * Real.log n ^ 2 ∧
      ∀ i ∈ Finset.Icc 1 ⌊Real.log n⌋₊, ¬ p ∣ (n + i)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1181.main := by
  rintro ⟨c1, hc1, h1⟩ ⟨c2, hc2, h2⟩
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  have hsq_nonneg : 0 ≤ Real.log (n : ℝ) ^ 2 := sq_nonneg _
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨p, hp, hplt, hndvd⟩ := hn1 hev
    refine ⟨p, hp, ?_, not_dvd_prod_of_forall hp hndvd⟩
    have hmono : (1 - c1) * Real.log (n : ℝ) ^ 2 ≤ (1 - min c1 c2) * Real.log (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left c1 c2]) hsq_nonneg
    linarith
  · obtain ⟨p, hp, hplt, hndvd⟩ := hn2 hodd
    refine ⟨p, hp, ?_, not_dvd_prod_of_forall hp hndvd⟩
    have hmono : (1 - c2) * Real.log (n : ℝ) ^ 2 ≤ (1 - min c1 c2) * Real.log (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_right c1 c2]) hsq_nonneg
    linarith

end OMA.R_erdos_1181_R1
