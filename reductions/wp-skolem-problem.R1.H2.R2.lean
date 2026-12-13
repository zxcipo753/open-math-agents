import OMAReductions.R_wp_skolem_problem_R1

/-!
# Reduction of `wp-skolem-problem.R1.H2`

Proves unconditionally that every non-degenerate linear recurrence `(c, x)` (`2 ≤ c.length`,
`x.length = c.length`, `c.getD 0 0 ≠ 0`) whose coefficients are all nonnegative (`∀ a ∈ c, 0 ≤ a`)
and whose initial values all have strict constant sign (`(∀ z ∈ x, 0 < z) ∨ (∀ z ∈ x, z < 0)`)
preserves that strict sign for every `n : ℕ` (`∀ n, 0 < seqOf p n` or `∀ n, seqOf p n < 0`),
hence never hits `0`.

Splits the remaining non-degenerate, sign-changing Skolem predicate via `ComputablePred.or` at
the classical Mignotte-Shorey-Tijdeman / Vereshchagin order-4 frontier:
- `H1`: orders `2 ≤ c.length ≤ 4`, and
- `H2`: orders `5 ≤ c.length`.
-/

namespace OMA.R_wp_skolem_problem_R1_H2_R2

open OMA.S_wp_skolem_problem
open scoped BigOperators

private lemma getD_eq_get {α : Type*} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

private lemma seqOf_pos_of_nonneg_pos (p : List ℤ × List ℤ)
    (hlen : 2 ≤ p.1.length) (hxeq : p.2.length = p.1.length)
    (hc0 : p.1.getD 0 0 ≠ 0) (hc : ∀ a ∈ p.1, 0 ≤ a) (hx : ∀ z ∈ p.2, 0 < z) :
    ∀ n : ℕ, 0 < seqOf p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < p.1.length
    · have hinit : seqOf p n = p.2.getD n 0 := by
        unfold seqOf
        exact (recurrenceOf p.1).mkSol_eq_init (fun i => p.2.getD i 0) ⟨n, hlt⟩
      rw [hinit, getD_eq_get p.2 0 n (by omega)]
      exact hx _ (List.getElem_mem (by omega))
    · have hge : p.1.length ≤ n := by omega
      have hsub : n = (n - p.1.length) + p.1.length := by omega
      have hrec : seqOf p ((n - p.1.length) + p.1.length) =
          ∑ i : Fin p.1.length, p.1.get i * seqOf p ((n - p.1.length) + i.val) := by
        unfold seqOf
        exact (recurrenceOf p.1).is_sol_mkSol (fun i => p.2.getD i 0) (n - p.1.length)
      rw [hsub, hrec]
      have h0_lt : 0 < p.1.length := by omega
      let i0 : Fin p.1.length := ⟨0, h0_lt⟩
      have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin p.1.length)),
          0 ≤ p.1.get i * seqOf p ((n - p.1.length) + i.val) := by
        intro i _
        have hci : 0 ≤ p.1.get i := hc _ (List.get_mem _ _)
        have hsi : 0 < seqOf p ((n - p.1.length) + i.val) := ih _ (by omega)
        exact mul_nonneg hci hsi.le
      have hterm0_pos : 0 < p.1.get i0 * seqOf p ((n - p.1.length) + i0.val) := by
        have hc0_eq : p.1.get i0 = p.1.getD 0 0 := by
          change p.1[0] = p.1.getD 0 0
          exact (getD_eq_get p.1 0 0 h0_lt).symm
        have hc0_nn : 0 ≤ p.1.get i0 := hc _ (List.get_mem _ _)
        have hc0_pos : 0 < p.1.get i0 := by rw [hc0_eq] at hc0_nn ⊢; omega
        have hs0_pos : 0 < seqOf p ((n - p.1.length) + i0.val) := ih _ (by omega)
        exact mul_pos hc0_pos hs0_pos
      exact Finset.sum_pos' hterm_nn ⟨i0, Finset.mem_univ i0, hterm0_pos⟩

private lemma seqOf_neg_of_nonneg_neg (p : List ℤ × List ℤ)
    (hlen : 2 ≤ p.1.length) (hxeq : p.2.length = p.1.length)
    (hc0 : p.1.getD 0 0 ≠ 0) (hc : ∀ a ∈ p.1, 0 ≤ a) (hx : ∀ z ∈ p.2, z < 0) :
    ∀ n : ℕ, seqOf p n < 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < p.1.length
    · have hinit : seqOf p n = p.2.getD n 0 := by
        unfold seqOf
        exact (recurrenceOf p.1).mkSol_eq_init (fun i => p.2.getD i 0) ⟨n, hlt⟩
      rw [hinit, getD_eq_get p.2 0 n (by omega)]
      exact hx _ (List.getElem_mem (by omega))
    · have hge : p.1.length ≤ n := by omega
      have hsub : n = (n - p.1.length) + p.1.length := by omega
      have hrec : seqOf p ((n - p.1.length) + p.1.length) =
          ∑ i : Fin p.1.length, p.1.get i * seqOf p ((n - p.1.length) + i.val) := by
        unfold seqOf
        exact (recurrenceOf p.1).is_sol_mkSol (fun i => p.2.getD i 0) (n - p.1.length)
      rw [hsub, hrec]
      have h0_lt : 0 < p.1.length := by omega
      let i0 : Fin p.1.length := ⟨0, h0_lt⟩
      have hneg_pos : 0 < ∑ i : Fin p.1.length, -(p.1.get i * seqOf p ((n - p.1.length) + i.val)) := by
        refine Finset.sum_pos' ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
        · intro i _
          have hci : 0 ≤ p.1.get i := hc _ (List.get_mem _ _)
          have hsi : seqOf p ((n - p.1.length) + i.val) < 0 := ih _ (by omega)
          have hmul : p.1.get i * seqOf p ((n - p.1.length) + i.val) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hci hsi.le
          omega
        · have hc0_eq : p.1.get i0 = p.1.getD 0 0 := by
            change p.1[0] = p.1.getD 0 0
            exact (getD_eq_get p.1 0 0 h0_lt).symm
          have hc0_nn : 0 ≤ p.1.get i0 := hc _ (List.get_mem _ _)
          have hc0_pos : 0 < p.1.get i0 := by rw [hc0_eq] at hc0_nn ⊢; omega
          have hs0_neg : seqOf p ((n - p.1.length) + i0.val) < 0 := ih _ (by omega)
          have hmul : p.1.get i0 * seqOf p ((n - p.1.length) + i0.val) < 0 :=
            mul_neg_of_pos_of_neg hc0_pos hs0_neg
          omega
      rw [Finset.sum_neg_distrib] at hneg_pos
      omega

private lemma computablePred_or {α : Type*} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a => P a ∨ Q a) := by
  rcases hP with ⟨dP, hcP⟩
  rcases hQ with ⟨dQ, hcQ⟩
  let : DecidablePred P := dP
  let : DecidablePred Q := dQ
  refine ⟨fun a => inferInstance, ?_⟩
  have heq : (fun a => decide (P a ∨ Q a)) =
      (fun a => cond (decide (P a)) true (decide (Q a))) := by
    funext a
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]
  rw [heq]
  exact hcP.cond (Computable.const true) hcQ

/-- Decidability of the non-degenerate, sign-changing Skolem problem for orders `2 ≤ k ≤ 4`
(Mignotte-Shorey-Tijdeman / Vereshchagin regime). -/
def H1 : Prop :=
  ComputablePred (fun p : List ℤ × List ℤ =>
    2 ≤ p.1.length ∧ p.1.length ≤ 4 ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧
      (∀ z ∈ p.2, z ≠ 0) ∧
      ¬ ((∀ a ∈ p.1, 0 ≤ a) ∧ ((∀ z ∈ p.2, 0 < z) ∨ (∀ z ∈ p.2, z < 0))) ∧
      ∃ n : ℕ, seqOf p n = 0)

/-- Decidability of the non-degenerate, sign-changing Skolem problem for orders `5 ≤ k`
(open frontier). -/
def H2 : Prop :=
  ComputablePred (fun p : List ℤ × List ℤ =>
    5 ≤ p.1.length ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧
      (∀ z ∈ p.2, z ≠ 0) ∧
      ¬ ((∀ a ∈ p.1, 0 ≤ a) ∧ ((∀ z ∈ p.2, 0 < z) ∨ (∀ z ∈ p.2, z < 0))) ∧
      ∃ n : ℕ, seqOf p n = 0)

theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R1.H2 := by
  intro h1 h2
  have hor := computablePred_or h1 h2
  have hEq :
      (fun p : List ℤ × List ℤ =>
        (2 ≤ p.1.length ∧ p.1.length ≤ 4 ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧
          (∀ z ∈ p.2, z ≠ 0) ∧
          ¬ ((∀ a ∈ p.1, 0 ≤ a) ∧ ((∀ z ∈ p.2, 0 < z) ∨ (∀ z ∈ p.2, z < 0))) ∧
          ∃ n : ℕ, seqOf p n = 0) ∨
        (5 ≤ p.1.length ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧
          (∀ z ∈ p.2, z ≠ 0) ∧
          ¬ ((∀ a ∈ p.1, 0 ≤ a) ∧ ((∀ z ∈ p.2, 0 < z) ∨ (∀ z ∈ p.2, z < 0))) ∧
          ∃ n : ℕ, seqOf p n = 0)) =
      (fun p : List ℤ × List ℤ =>
        2 ≤ p.1.length ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ (∀ z ∈ p.2, z ≠ 0) ∧
          ∃ n : ℕ, seqOf p n = 0) := by
    funext p
    apply propext
    constructor
    · rintro (⟨h2l, _, hxeq, hc0, hxne, _, hzero⟩ | ⟨h5l, hxeq, hc0, hxne, _, hzero⟩)
      · exact ⟨h2l, hxeq, hc0, hxne, hzero⟩
      · exact ⟨by omega, hxeq, hc0, hxne, hzero⟩
    · rintro ⟨h2l, hxeq, hc0, hxne, n, hn⟩
      have hsign : ¬ ((∀ a ∈ p.1, 0 ≤ a) ∧ ((∀ z ∈ p.2, 0 < z) ∨ (∀ z ∈ p.2, z < 0))) := by
        rintro ⟨hc, hxpos | hxneg⟩
        · have hpos := seqOf_pos_of_nonneg_pos p h2l hxeq hc0 hc hxpos n
          omega
        · have hneg := seqOf_neg_of_nonneg_neg p h2l hxeq hc0 hc hxneg n
          omega
      by_cases h4 : p.1.length ≤ 4
      · exact Or.inl ⟨h2l, h4, hxeq, hc0, hxne, hsign, n, hn⟩
      · exact Or.inr ⟨by omega, hxeq, hc0, hxne, hsign, n, hn⟩
  rwa [hEq] at hor

end OMA.R_wp_skolem_problem_R1_H2_R2
