import OMAStatements.S_erdos_201

/-!
# Unconditional `1 ≤ G3 N ≤ R3 N` Bounds, Pure-`ℕ` Dyadic-Ratio Reduction, and Parity Split for `erdos-201`

Unconditionally proves:
1. `G3 N ≤ R3 N` for every `N : ℕ` (since `Finset.Icc (1 : ℤ) N` has cardinality `N`).
2. `1 ≤ G3 N` for every `1 ≤ N` (every nonempty `Finset ℤ` contains a singleton `{a}`, which is
   trivially `ThreeAPFree`, so `1 ≤ addRothNumber A`).
3. Consequently `1 ≤ (R3 N : ℝ) / (G3 N : ℝ)` for all `1 ≤ N`, eliminating `Tendsto`, `𝓝`, `ℝ`,
   and real division completely: `Tendsto (fun N => (R3 N : ℝ) / (G3 N : ℝ)) atTop (𝓝 1)` follows
   from the pure-`ℕ` dyadic inequality `2 ^ k * R3 N ≤ (2 ^ k + 1) * G3 N`.

Splits the pure-`ℕ` dyadic ratio core cleanly by the parity of `N` into:
- `H1`: even orders `Even N`;
- `H2`: odd orders `Odd N`.
-/

namespace OMA.R_erdos_201_R1

open Filter Topology OMA.S_erdos_201

private lemma G3_le_R3 (N : ℕ) : G3 N ≤ R3 N := by
  apply Nat.sInf_le
  refine ⟨Finset.Icc (1 : ℤ) N, ?_, rfl⟩
  simp

private lemma one_le_G3 {N : ℕ} (hN : 1 ≤ N) : 1 ≤ G3 N := by
  have hne : {r : ℕ | ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = r}.Nonempty :=
    ⟨R3 N, Finset.Icc (1 : ℤ) N, by simp, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨A, hAcard, rfl⟩
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hAne
  have hsub : ({a} : Finset ℤ) ⊆ A := Finset.singleton_subset_iff.mpr ha
  calc 1 = addRothNumber ({a} : Finset ℤ) := (addRothNumber_singleton a).symm
    _ ≤ addRothNumber A := addRothNumber.monotone hsub

/-- Pure-`ℕ` dyadic upper-ratio core on even orders `Even N`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, Even N → 2 ^ k * R3 N ≤ (2 ^ k + 1) * G3 N

/-- Pure-`ℕ` dyadic upper-ratio core on odd orders `Odd N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, Odd N → 2 ^ k * R3 N ≤ (2 ^ k + 1) * G3 N

theorem main : H1 → H2 → type_of% @OMA.S_erdos_201.main := by
  intro hev hodd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk_pow : 1 / ((2 ^ (k + 1) : ℕ) : ℝ) < ε := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc 1 / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hpos hle
      _ < ε := by push_cast; exact hk
  have hev_all : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 ^ (k + 1) * R3 N ≤ (2 ^ (k + 1) + 1) * G3 N := by
    filter_upwards [hev (k + 1), hodd (k + 1), eventually_ge_atTop 1] with N hE hO hN1
    refine ⟨hN1, ?_⟩
    rcases Nat.even_or_odd N with h | h
    · exact hE h
    · exact hO h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, hrat⟩ := hN₀ N hN
  have hGpos : (0 : ℝ) < (G3 N : ℝ) := by exact_mod_cast (show 0 < G3 N by have := one_le_G3 hN1; omega)
  have hGR : (G3 N : ℝ) ≤ (R3 N : ℝ) := by exact_mod_cast G3_le_R3 N
  have hge1 : (1 : ℝ) ≤ (R3 N : ℝ) / (G3 N : ℝ) := (one_le_div hGpos).mpr hGR
  have h2pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  have hratR : ((2 ^ (k + 1) : ℕ) : ℝ) * (R3 N : ℝ) ≤
      (((2 ^ (k + 1) : ℕ) : ℝ) + 1) * (G3 N : ℝ) := by
    exact_mod_cast hrat
  have hle_up : (R3 N : ℝ) / (G3 N : ℝ) ≤ 1 + 1 / ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hGpos]
    have hmul : ((2 ^ (k + 1) : ℕ) : ℝ) * ((1 + 1 / ((2 ^ (k + 1) : ℕ) : ℝ)) * (G3 N : ℝ)) =
        (((2 ^ (k + 1) : ℕ) : ℝ) + 1) * (G3 N : ℝ) := by
      field_simp [h2pos.ne']
    nlinarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end OMA.R_erdos_201_R1
