import OMAReductions.R_opg_exponential_algorithms_for_knapsack_R1

/-!
# Reduction of `opg-exponential-algorithms-for-knapsack.R1.H2`

Proves unconditionally via the positive-item sum `P(items) = ∑ i, max(items[i], 0)` that for
every `target ≥ 0`:
1. `target = 0` is always a YES instance (`selected = ∅`);
2. `target = P(items)` is always a YES instance (`selected = {i | 0 < items[i]}`);
3. `P(items) < target` is always a NO instance (since every subset sum is bounded above by
   `P(items)`), discharging `items = []` and all nonpositive lists automatically.

Reduces `opg-exponential-algorithms-for-knapsack.R1.H2` to:
- `H1`: a linear-time Word-RAM pre-check wrapper computing `P(items)` and directly answering
  `target = 0`, `target = P(items)`, and `P(items) < target` before delegating interior instances
  to `P`, and
- `H2`: the sub-`2^{(n+2)/3}` solver restricted to strictly interior instances
  `1 ≤ items.length`, `0 < target`, and `target < P(items)`.
-/

namespace OMA.R_opg_exponential_algorithms_for_knapsack_R1_H2_R1

open OMA.S_opg_exponential_algorithms_for_knapsack
open scoped BigOperators

private lemma subset_sum_le_posSum (items : List ℤ) (selected : Finset (Fin items.length)) :
    ∑ i ∈ selected, items.get i ≤
      ∑ i : Fin items.length, if 0 < items.get i then items.get i else 0 := by
  calc
    ∑ i ∈ selected, items.get i
        ≤ ∑ i ∈ selected, if 0 < items.get i then items.get i else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h <;> omega
    _ ≤ ∑ i : Fin items.length, if 0 < items.get i then items.get i else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected) ?_
          intro i _ _
          split_ifs with h <;> omega

private lemma exists_subset_sum_eq_posSum (items : List ℤ) :
    ∃ selected : Finset (Fin items.length),
      ∑ i ∈ selected, items.get i =
        ∑ i : Fin items.length, if 0 < items.get i then items.get i else 0 := by
  refine ⟨Finset.univ.filter (fun i : Fin items.length => 0 < items.get i), ?_⟩
  rw [Finset.sum_filter]

private lemma length_add_one_le_inputBits (items : List ℤ) (target : ℤ) :
    items.length + 1 ≤ inputBits items target := by
  unfold inputBits integerBits
  have hsum : items.length ≤ (items.map (fun z : ℤ => z.natAbs.log2 + 2)).sum := by
    induction items with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  omega

/-- Linear-time Word-RAM pre-check wrapper handling `target = 0`, `target = P(items)`, and
`P(items) < target` directly, and delegating strictly interior instances `0 < target < P(items)`
to a given program `P`. -/
def H1 : Prop :=
  ∀ P : List Instruction,
    ∃ (Q : List Instruction) (A B : ℕ),
      ∀ (items : List ℤ) (target : ℤ) (K : ℕ), 0 ≤ target → 0 < K →
        let posSum : ℤ := ∑ i : Fin items.length, if 0 < items.get i then items.get i else 0
        (target = 0 ∨ target = posSum →
          ∃ t₀ : ℕ, t₀ ≤ A * items.length + B ∧
            ((step Q (K * wordWidth items target))^[t₀] (initial items target)).answer =
              some true) ∧
        (posSum < target →
          ∃ t₀ : ℕ, t₀ ≤ A * items.length + B ∧
            ((step Q (K * wordWidth items target))^[t₀] (initial items target)).answer =
              some false) ∧
        (0 < target ∧ target < posSum →
          ∃ t₀ : ℕ, t₀ ≤ A * items.length + B ∧
            ∀ t : ℕ,
              ((step Q (K * wordWidth items target))^[t₀ + t] (initial items target)).answer =
                ((step P (K * wordWidth items target))^[t] (initial items target)).answer)

/-- Sub-`2^{(n+2)/3}` Word-RAM subset-sum solver restricted to strictly interior instances
`1 ≤ items.length` and `0 < target < ∑ i, max(items[i], 0)`. -/
def H2 : Prop :=
  ∃ (program : List Instruction) (C K exponent : ℕ), 0 < C ∧ 0 < K ∧
    ∀ (items : List ℤ) (target : ℤ),
      1 ≤ items.length → 0 < target →
      target < (∑ i : Fin items.length, if 0 < items.get i then items.get i else 0) →
      ∃ (t : ℕ) (answer : Bool),
        t ≤ C * (inputBits items target) ^ exponent * 2 ^ ((items.length + 2) / 3) ∧
        ((step program (K * wordWidth items target))^[t] (initial items target)).answer =
          some answer ∧
        (answer = true ↔
          ∃ selected : Finset (Fin items.length), ∑ i ∈ selected, items.get i = target)

theorem main : H1 → H2 → OMA.R_opg_exponential_algorithms_for_knapsack_R1.H2 := by
  intro hwrap hcore
  obtain ⟨P, C, K, exponent, hC, hK, hP⟩ := hcore
  obtain ⟨Q, A, B, hQ⟩ := hwrap P
  refine ⟨Q, C + A + B, K, max exponent 1, by omega, hK, ?_⟩
  intro items target htarget
  let posSum : ℤ := ∑ i : Fin items.length, if 0 < items.get i then items.get i else 0
  have hbits_ge : items.length + 1 ≤ inputBits items target :=
    length_add_one_le_inputBits items target
  have hbits_pos : 1 ≤ inputBits items target := by omega
  have hlen_le_bits : items.length ≤ inputBits items target := by omega
  have hpow_ge_one : 1 ≤ 2 ^ ((items.length + 2) / 3) := Nat.one_le_two_pow
  have hpow_ge_bits : inputBits items target ≤ (inputBits items target) ^ max exponent 1 := by
    calc
      inputBits items target = (inputBits items target) ^ 1 := (pow_one _).symm
      _ ≤ (inputBits items target) ^ max exponent 1 :=
        Nat.pow_le_pow_right hbits_pos (le_max_right _ _)
  have hpow_exp :
      (inputBits items target) ^ exponent ≤ (inputBits items target) ^ max exponent 1 :=
    Nat.pow_le_pow_right hbits_pos (le_max_left _ _)
  have hlin_bound : ∀ t₀ : ℕ, t₀ ≤ A * items.length + B →
      t₀ ≤ (A + B) * (inputBits items target) ^ max exponent 1 * 2 ^ ((items.length + 2) / 3) := by
    intro t₀ ht₀
    calc
      t₀ ≤ A * items.length + B := ht₀
      _ ≤ A * inputBits items target + B * inputBits items target :=
            Nat.add_le_add (Nat.mul_le_mul_left A hlen_le_bits)
              (Nat.le_mul_of_pos_right B hbits_pos)
      _ = (A + B) * inputBits items target := (Nat.add_mul A B _).symm
      _ ≤ (A + B) * (inputBits items target) ^ max exponent 1 :=
            Nat.mul_le_mul_left _ hpow_ge_bits
      _ = (A + B) * (inputBits items target) ^ max exponent 1 * 1 := (mul_one _).symm
      _ ≤ (A + B) * (inputBits items target) ^ max exponent 1 * 2 ^ ((items.length + 2) / 3) :=
            Nat.mul_le_mul_left _ hpow_ge_one
  have hAB_le_CAB :
      (A + B) * (inputBits items target) ^ max exponent 1 * 2 ^ ((items.length + 2) / 3) ≤
        (C + A + B) * (inputBits items target) ^ max exponent 1 * 2 ^ ((items.length + 2) / 3) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hQyes, hQno, hQint⟩ := hQ items target K htarget hK
  by_cases h0eq : target = 0 ∨ target = posSum
  · obtain ⟨t₀, ht₀, hans⟩ := hQyes h0eq
    refine ⟨t₀, true, (hlin_bound t₀ ht₀).trans hAB_le_CAB, hans, ?_⟩
    simp only [true_iff]
    rcases h0eq with rfl | rfl
    · exact ⟨∅, by simp⟩
    · exact exists_subset_sum_eq_posSum items
  · by_cases hgt : posSum < target
    · obtain ⟨t₀, ht₀, hans⟩ := hQno hgt
      refine ⟨t₀, false, (hlin_bound t₀ ht₀).trans hAB_le_CAB, hans, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists]
      intro selected hsum
      have hle := subset_sum_le_posSum items selected
      change ∑ i ∈ selected, items.get i ≤ posSum at hle
      omega
    · have ht_pos : 0 < target := by
        have hne0 : target ≠ 0 := fun h => h0eq (Or.inl h)
        omega
      have ht_lt : target < posSum := by
        have hneP : target ≠ posSum := fun h => h0eq (Or.inr h)
        omega
      have hlen1 : 1 ≤ items.length := by
        by_contra hlt
        have h0 : items.length = 0 := by omega
        have hp0 : posSum = 0 := by
          dsimp only [posSum]
          have : IsEmpty (Fin items.length) := by rw [h0]; infer_instance
          simp
        omega
      obtain ⟨t₀, ht₀, hsim⟩ := hQint ⟨ht_pos, ht_lt⟩
      obtain ⟨t, answer, ht, hans, hiff⟩ := hP items target hlen1 ht_pos ht_lt
      refine ⟨t₀ + t, answer, ?_, by rw [hsim t]; exact hans, hiff⟩
      have ht₀_b := hlin_bound t₀ ht₀
      have ht_b : t ≤ C * (inputBits items target) ^ max exponent 1 * 2 ^ ((items.length + 2) / 3) :=
        le_trans ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpow_exp))
      calc
        t₀ + t ≤ (A + B) * (inputBits items target) ^ max exponent 1 *
                    2 ^ ((items.length + 2) / 3) +
                  C * (inputBits items target) ^ max exponent 1 *
                    2 ^ ((items.length + 2) / 3) := Nat.add_le_add ht₀_b ht_b
        _ = (C + A + B) * (inputBits items target) ^ max exponent 1 *
              2 ^ ((items.length + 2) / 3) := by ring

end OMA.R_opg_exponential_algorithms_for_knapsack_R1_H2_R1
