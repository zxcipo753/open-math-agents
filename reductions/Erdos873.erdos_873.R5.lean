import FormalConjectures.ErdosProblems.«873»

/-!
# Small-Scale Discharge and Growth-Rate Split of Erdos Problem 873

Unconditionally proves `F a X k = 0 < (X ^ ε).toEReal` for all `0 < X ≤ 1` and `k ≥ 1`,
and splits the large-scale `X > 1` problem into polynomially bounded sequences and
super-polynomial sequences.
-/

namespace OMA.R_Erdos873_erdos_873_R5

open Erdos873

/-- Polynomially bounded strictly increasing positive sequences for scales `X > 1`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    (∃ C d : ℕ, ∀ n : ℕ, a n ≤ C * (n + 1) ^ d) →
    ∃ k ≥ 1, ∀ X : ℝ, 1 < X → F a X k < (X ^ ε).toEReal

/-- Super-polynomial strictly increasing positive sequences for scales `X > 1`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    (∀ C d : ℕ, ∃ n : ℕ, C * (n + 1) ^ d < a n) →
    ∃ k ≥ 1, ∀ X : ℝ, 1 < X → F a X k < (X ^ ε).toEReal

private lemma F_eq_zero_of_le_one {a : ℕ → ℕ} {X : ℝ} {k : ℕ}
    (ha0 : 0 < a 0) (hmono : StrictMono a) (_hk : 1 ≤ k) (hX : X ≤ 1) :
    F a X k = 0 := by
  have hempty : {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hpos_all : ∀ m ∈ Finset.range k, a (i + m) ≠ 0 := by
      intro m _
      have hge : a 0 ≤ a (i + m) := hmono.monotone (Nat.zero_le _)
      omega
    have hlcm_ne : (Finset.range k).lcm (fun m => a (i + m)) ≠ 0 := by
      intro h0'
      rw [Finset.lcm_eq_zero_iff] at h0'
      rcases h0' with ⟨m, hm, ham⟩
      exact hpos_all m hm ham
    have hlcm_ge : 1 ≤ (Finset.range k).lcm (fun m => a (i + m)) :=
      Nat.pos_of_ne_zero hlcm_ne
    have hlcm_real : (1 : ℝ) ≤ (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr hlcm_ge
    exact le_trans hX hlcm_real
  simp [F, hempty]

theorem main : H1 → H2 → type_of% @Erdos873.erdos_873 := by
  intro h1 h2 a ε hε ha0 hmono
  have hk_exists : ∃ k ≥ 1, ∀ X : ℝ, 1 < X → F a X k < (X ^ ε).toEReal := by
    by_cases hpoly : ∃ C d : ℕ, ∀ n : ℕ, a n ≤ C * (n + 1) ^ d
    · exact h1 a ε hε ha0 hmono hpoly
    · push Not at hpoly
      exact h2 a ε hε ha0 hmono hpoly
  rcases hk_exists with ⟨k, hk, hbig⟩
  refine ⟨k, fun X hX => ?_⟩
  by_cases hX1 : 1 < X
  · exact hbig X hX1
  · have hF0 : F a X k = 0 := F_eq_zero_of_le_one ha0 hmono hk (le_of_not_gt hX1)
    rw [hF0]
    have hpos : (0 : ℝ) < X ^ ε := Real.rpow_pos_of_pos hX ε
    have h0 : ((0 : ℕ∞) : EReal) = (0 : ℝ).toEReal := by simp
    rw [h0]
    exact EReal.coe_lt_coe_iff.mpr hpos

end OMA.R_Erdos873_erdos_873_R5
