import OMAStatements.S_prg_robp_log_seed

/-
Strict-stretch and non-degenerate reduction for optimal ROBP pseudorandom generators.

Proves directly in Lean 4:
1. Uniform fraction bounds (`0 ≤ frac P ≤ 1`) and exactness for constant predicates.
2. Direct elimination of degenerate read-once branching program parameter regimes:
   - `w = 0` (empty state space),
   - `w = 1` (single state, constant output independent of input bits, exact zero error),
   - `n = 0` (covered by `n ≤ s` with exact zero error),
   - `p = 0` (satisfied with error at most `2^{-0} = 1` from `0 ≤ frac ≤ 1`).
3. Exact uniform prefix-projection theorem (`n ≤ s`): whenever the seed length `s` is at
   least the output length `n`, outputting the first `n` bits of a uniform `s`-bit seed
   achieves exact zero error on every ROBP of arbitrary width `w` (eliminating all
   exponential-width `w ≥ 2^n`, tiny-error `p ≥ n`, and small-`n` regimes).

This reduces the optimal ROBP PRG problem to two explicit obligations:
- `H1`: an outstanding polynomial-time piecewise dispatch lemma combining a nontrivial-regime
  generator with seed-prefix projection and constant zero-padding on degenerate inputs.
- `H2`: existence of an explicit logarithmic-seed PRG strictly on the non-degenerate
  strict-stretch regime (`n ≥ 1`, `w ≥ 2`, `p ≥ 1`, `s < n`).
-/

namespace OMA.R_prg_robp_log_seed_R1

open OMA.S_prg_robp_log_seed
open scoped BigOperators Classical

private lemma frac_nonneg {t : ℕ} (P : (Fin t → Bool) → Bool) : 0 ≤ frac P := by
  unfold frac
  positivity

private lemma frac_le_one {t : ℕ} (P : (Fin t → Bool) → Bool) : frac P ≤ 1 := by
  unfold frac
  have hcard : (Finset.univ.filter fun r : Fin t → Bool => P r = true).card ≤ 2 ^ t := by
    calc
      (Finset.univ.filter fun r : Fin t → Bool => P r = true).card
          ≤ (Finset.univ : Finset (Fin t → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ t := by simp [Fintype.card_bool, Fintype.card_fin]
  have hcast : ((Finset.univ.filter fun r : Fin t → Bool => P r = true).card : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast hcard
  exact (div_le_one (by positivity)).mpr hcast

private lemma frac_const {t : ℕ} (b : Bool) :
    frac (fun _ : Fin t → Bool => b) = if b = true then 1 else 0 := by
  unfold frac
  cases b
  · simp
  · simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity)

private lemma eval_width_one {n : ℕ} (B : ROBP n 1) (x : List Bool) :
    B.eval x = B.accept 0 := by
  unfold ROBP.eval
  congr 1
  exact Subsingleton.elim _ _

private lemma eval_len_zero {w : ℕ} (B : ROBP 0 w) (x : List Bool) :
    B.eval x = B.accept B.start := by
  simp [ROBP.eval]

private lemma list_ofFn_take_eq {n s : ℕ} (hle : n ≤ s) (r : Fin s → Bool) :
    (List.ofFn r).take n = List.ofFn (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 hle⟩) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hle]
  · intro i h1 h2
    simp

private lemma frac_prefix_proj {n s : ℕ} (hle : n ≤ s) (P : (Fin n → Bool) → Bool) :
    frac (fun r : Fin s → Bool => P (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 hle⟩)) =
      frac P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  let e : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin k) Bool)
  have hproj : ∀ r : Fin (n + k) → Bool,
      (e r).1 = fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n k)⟩ := by
    intro r
    funext i
    change r (finSumFinEquiv (Sum.inl i)) = _
    rw [finSumFinEquiv_apply_left]
    rfl
  have hsum :
      (Finset.univ.filter fun r : Fin (n + k) → Bool =>
          P (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n k)⟩) = true).card =
        (Finset.univ.filter fun x : Fin n → Bool => P x = true).card * 2 ^ k := by
    have h1 := e.sum_comp (fun p : (Fin n → Bool) × (Fin k → Bool) =>
      if P p.1 = true then (1 : ℕ) else 0)
    simp only [hproj] at h1
    rw [Fintype.sum_prod_type] at h1
    have hinner : ∀ x : Fin n → Bool,
        (∑ _y : Fin k → Bool, if P x = true then (1 : ℕ) else 0) =
          2 ^ k * (if P x = true then (1 : ℕ) else 0) := fun x => by
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
    simp_rw [hinner] at h1
    have h2 :
        ∑ x : Fin n → Bool, 2 ^ k * (if P x = true then (1 : ℕ) else 0) =
          2 ^ k * ∑ x : Fin n → Bool, (if P x = true then (1 : ℕ) else 0) :=
      (Finset.mul_sum _ _ _).symm
    rw [h2] at h1
    have hcardL :
        (Finset.univ.filter fun r : Fin (n + k) → Bool =>
            P (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n k)⟩) = true).card =
          ∑ r : Fin (n + k) → Bool,
            if P (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right n k)⟩) = true
            then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
    have hcardR :
        (Finset.univ.filter fun x : Fin n → Bool => P x = true).card =
          ∑ x : Fin n → Bool, if P x = true then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
    rw [hcardL, hcardR, h1, mul_comm]
  unfold frac
  rw [hsum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

/-- Polynomial-time piecewise dispatch lemma: given a constant `c ≥ 1` and a polynomial-time
generator `G₀`, there exists a polynomial-time generator `G` that agrees with `G₀` on all
strict-stretch non-degenerate queries (`1 ≤ n`, `2 ≤ w`, `1 ≤ p`, `s < n`), outputs the
first `n` bits of the seed when `n ≤ s`, and outputs `List.replicate n false` otherwise. -/
def H1 : Prop :=
  ∀ (G₀ : List Bool → List Bool) (c : ℕ), 1 ≤ c → PolyTimeFun G₀ →
    ∃ G : List Bool → List Bool, PolyTimeFun G ∧
      ∀ (n w p : ℕ),
        let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
        ∀ r : Fin s → Bool,
          G (unary n ++ unary w ++ unary p ++ List.ofFn r) =
            if n ≤ s then (List.ofFn r).take n
            else if 2 ≤ w ∧ 1 ≤ p then G₀ (unary n ++ unary w ++ unary p ++ List.ofFn r)
            else List.replicate n false

/-- Strict-stretch non-degenerate ROBP PRG existence: there exist an explicit polynomial-time
generator `G₀` and a positive constant `c ≥ 1` that output `n` bits and fool every read-once
branching program of length `n ≥ 1` and width `w ≥ 2` to error `2^{-p}` (`p ≥ 1`) whenever
the seed length `s = c * (⌈log₂(n+1)⌉ + ⌈log₂(w+1)⌉ + p + 1)` satisfies `s < n`. -/
def H2 : Prop :=
  ∃ (G₀ : List Bool → List Bool) (c : ℕ), 1 ≤ c ∧ PolyTimeFun G₀ ∧
    ∀ (n w p : ℕ), 1 ≤ n → 2 ≤ w → 1 ≤ p →
      let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
      s < n →
      (∀ r : Fin s → Bool, (G₀ (unary n ++ unary w ++ unary p ++ List.ofFn r)).length = n) ∧
      ∀ B : ROBP n w,
        |frac (fun r : Fin s → Bool => B.eval (G₀ (unary n ++ unary w ++ unary p ++ List.ofFn r))) -
            frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p

theorem main : H1 → H2 → type_of% @OMA.S_prg_robp_log_seed.main := by
  rintro h1 ⟨G₀, c, hc, hpoly₀, hG₀⟩
  obtain ⟨G, hpolyG, hG_eq⟩ := h1 G₀ c hc hpoly₀
  refine ⟨G, c, hpolyG, fun n w p => ?_⟩
  intro s
  by_cases hns : n ≤ s
  · constructor
    · intro r
      rw [hG_eq n w p r, if_pos hns, List.length_take, List.length_ofFn, Nat.min_eq_left hns]
    · intro B
      have heq_fn :
          (fun r : Fin s → Bool => B.eval (G (unary n ++ unary w ++ unary p ++ List.ofFn r))) =
          (fun r : Fin s → Bool =>
            B.eval (List.ofFn (fun i : Fin n => r ⟨i.1, lt_of_lt_of_le i.2 hns⟩))) := by
        funext r
        rw [hG_eq n w p r, if_pos hns, list_ofFn_take_eq hns r]
      rw [heq_fn, frac_prefix_proj hns (fun x : Fin n → Bool => B.eval (List.ofFn x)), sub_self,
        abs_zero]
      positivity
  · have hsn : s < n := Nat.lt_of_not_ge hns
    have hn1 : 1 ≤ n := by omega
    by_cases hwp : 2 ≤ w ∧ 1 ≤ p
    · have hspec := hG₀ n w p hn1 hwp.1 hwp.2 hsn
      constructor
      · intro r
        rw [hG_eq n w p r, if_neg hns, if_pos hwp]
        exact hspec.1 r
      · intro B
        have heq_fn :
            (fun r : Fin s → Bool => B.eval (G (unary n ++ unary w ++ unary p ++ List.ofFn r))) =
            (fun r : Fin s → Bool => B.eval (G₀ (unary n ++ unary w ++ unary p ++ List.ofFn r))) := by
          funext r
          rw [hG_eq n w p r, if_neg hns, if_pos hwp]
        rw [heq_fn]
        exact hspec.2 B
    · constructor
      · intro r
        rw [hG_eq n w p r, if_neg hns, if_neg hwp, List.length_replicate]
      · intro B
        by_cases hp0 : p = 0
        · subst hp0
          rw [pow_zero]
          have h1_nn := frac_nonneg (fun r : Fin s → Bool =>
            B.eval (G (unary n ++ unary w ++ unary 0 ++ List.ofFn r)))
          have h1_le := frac_le_one (fun r : Fin s → Bool =>
            B.eval (G (unary n ++ unary w ++ unary 0 ++ List.ofFn r)))
          have h2_nn := frac_nonneg (fun x : Fin n → Bool => B.eval (List.ofFn x))
          have h2_le := frac_le_one (fun x : Fin n → Bool => B.eval (List.ofFn x))
          rw [abs_le]
          constructor <;> linarith
        · have hwlt : w < 2 := by omega
          rcases w with _ | w'
          · exact Fin.elim0 B.start
          · have hw'0 : w' = 0 := by omega
            subst hw'0
            have hconst1 :
                (fun r : Fin s → Bool =>
                  B.eval (G (unary n ++ unary 1 ++ unary p ++ List.ofFn r))) =
                (fun _ : Fin s → Bool => B.accept 0) := by
              funext r; exact eval_width_one B _
            have hconst2 :
                (fun x : Fin n → Bool => B.eval (List.ofFn x)) =
                (fun _ : Fin n → Bool => B.accept 0) := by
              funext x; exact eval_width_one B _
            rw [hconst1, hconst2, frac_const, frac_const, sub_self, abs_zero]
            positivity

end OMA.R_prg_robp_log_seed_R1
