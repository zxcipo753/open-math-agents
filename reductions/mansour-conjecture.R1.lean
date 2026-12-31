import OMAStatements.S_mansour_conjecture

/-
Iterated width-truncation, Fourier L2 stability, and degree-sparsity reduction for
Mansour's conjecture.

Proves Walsh-Fourier character orthogonality, Parseval's identity, an L2 Fourier
perturbation inequality, satisfiable-term cardinality bounds, per-term literal
deduplication, contradiction removal, single-term subcube concentration, and a
telescoping iterated logarithmic width-truncation theorem directly in Lean 4.

Every DNF with at least two terms is approximated within L2 Fourier error epsilon/4 by
a non-contradictory DNF with variable-deduplicated terms whose term widths are
self-consistently bounded by the logarithmic cutoff in its own term count, eliminating
all degenerate regimes (epsilon at least 1, constant or empty DNFs, single-term DNFs,
repeated or contradictory literals within terms, and super-logarithmic terms) and
reducing Mansour's conjecture to two complementary obligations:
- `H1`: Linial-Mansour-Nisan degree concentration for bounded-width DNFs.
- `H2`: Fourier sparsity for self-consistently width-bounded, degree-concentrated DNFs.
-/

namespace OMA.R_mansour_conjecture_R1

open OMA.S_mansour_conjecture
open scoped BigOperators Classical

private lemma pmOne_sq (b : Bool) : pmOne b ^ 2 = 1 := by
  cases b <;> norm_num [pmOne]

private lemma pmOne_mul_self (b : Bool) : pmOne b * pmOne b = 1 := by
  cases b <;> norm_num [pmOne]

private lemma pmOne_sub_sq (a b : Bool) :
    (pmOne a - pmOne b) ^ 2 = if a = b then 0 else 4 := by
  cases a <;> cases b <;> norm_num [pmOne]

private lemma sum_powerset_prod {α : Type*} [DecidableEq α] (U : Finset α) (g : α → ℝ) :
    ∑ S ∈ U.powerset, ∏ i ∈ S, g i = ∏ i ∈ U, (1 + g i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
    · have himg :
          ∑ S ∈ s.powerset.image (insert a), ∏ i ∈ S, g i =
            g a * ∑ S ∈ s.powerset, ∏ i ∈ S, g i := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          rw [Finset.prod_insert haS]
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T => Finset.erase T a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hmem
      rcases Finset.mem_image.mp hmem with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

private lemma sum_walshChar_mul {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S x * walshChar S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have hrew :
      ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ S, (pmOne (x i) * pmOne (y i)) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [walshChar, Finset.prod_mul_distrib]
  rw [hrew, sum_powerset_prod]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, pmOne_mul_self]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i
    · exact (hi (hx.trans hy.symm)).elim
    · norm_num [pmOne]
    · norm_num [pmOne]
    · exact (hi (hx.trans hy.symm)).elim

private lemma parseval_general {n : ℕ} (a : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), ((∑ x : Fin n → Bool, a x * walshChar S x) / (2 : ℝ) ^ n) ^ 2 =
      (∑ x : Fin n → Bool, (a x) ^ 2) / (2 : ℝ) ^ n := by
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hnum :
      ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, a x * walshChar S x) ^ 2 =
        (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (a x) ^ 2 := by
    calc
      ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, a x * walshChar S x) ^ 2
          = ∑ S : Finset (Fin n), ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (a x * a y) * (walshChar S x * walshChar S y) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
              (a x * a y) * (walshChar S x * walshChar S y) := Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ S : Finset (Fin n),
              (a x * a y) * (walshChar S x * walshChar S y) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
              (a x * a y) * (if x = y then (2 : ℝ) ^ n else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, sum_walshChar_mul]
      _ = ∑ x : Fin n → Bool, (a x * a x) * (2 : ℝ) ^ n := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = (2 : ℝ) ^ n * ∑ x : Fin n → Bool, (a x) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
  calc
    ∑ S : Finset (Fin n), ((∑ x : Fin n → Bool, a x * walshChar S x) / (2 : ℝ) ^ n) ^ 2
        = (∑ S : Finset (Fin n), (∑ x : Fin n → Bool, a x * walshChar S x) ^ 2) /
            ((2 : ℝ) ^ n) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => by rw [div_pow]
    _ = ((2 : ℝ) ^ n * ∑ x : Fin n → Bool, (a x) ^ 2) / ((2 : ℝ) ^ n) ^ 2 := by rw [hnum]
    _ = (∑ x : Fin n → Bool, (a x) ^ 2) / (2 : ℝ) ^ n := by
          field_simp [h2ne]

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1 := by
  have h := parseval_general (fun x : Fin n → Bool => pmOne (f x))
  unfold OMA.S_mansour_conjecture.fourierCoeff
  rw [h]
  have hsum : ∑ x : Fin n → Bool, (pmOne (f x)) ^ 2 = (2 : ℝ) ^ n := by
    simp [pmOne_sq]
  rw [hsum, div_self (by positivity)]

private lemma parseval_sub {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), (fourierCoeff f S - fourierCoeff g S) ^ 2 =
      4 * ((Finset.univ.filter fun x : Fin n → Bool => f x ≠ g x).card : ℝ) / (2 : ℝ) ^ n := by
  have hrew : ∀ S : Finset (Fin n),
      fourierCoeff f S - fourierCoeff g S =
        (∑ x : Fin n → Bool, (pmOne (f x) - pmOne (g x)) * walshChar S x) / (2 : ℝ) ^ n := by
    intro S
    unfold OMA.S_mansour_conjecture.fourierCoeff
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hrew]
  rw [parseval_general]
  congr 1
  calc
    ∑ x : Fin n → Bool, (pmOne (f x) - pmOne (g x)) ^ 2
        = ∑ x : Fin n → Bool, if f x ≠ g x then (4 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pmOne_sub_sq]
          by_cases hfg : f x = g x <;> simp [hfg]
    _ = ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x ≠ g x), (4 : ℝ) := by
          rw [Finset.sum_filter]
    _ = 4 * ((Finset.univ.filter fun x : Fin n → Bool => f x ≠ g x).card : ℝ) := by
          simp [mul_comm]

private lemma l2_transfer {n : ℕ} {f g : (Fin n → Bool) → Bool} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {F : Finset (Finset (Fin n))}
    (hdiff : ∑ S : Finset (Fin n), (fourierCoeff f S - fourierCoeff g S) ^ 2 ≤ ε ^ 2 / 16)
    (hconc : 1 - ε / 2 ≤ ∑ S ∈ F, (fourierCoeff g S) ^ 2) :
    1 - ε ≤ ∑ S ∈ F, (fourierCoeff f S) ^ 2 := by
  have hpt : ∀ S : Finset (Fin n),
      (1 - ε / 4) * (fourierCoeff g S) ^ 2 -
        (4 / ε) * (fourierCoeff f S - fourierCoeff g S) ^ 2 ≤
        (fourierCoeff f S) ^ 2 := by
    intro S
    set a := fourierCoeff f S
    set b := fourierCoeff g S
    have hq : 0 ≤ (ε / 2 * b - 2 * (b - a)) ^ 2 + ε * (b - a) ^ 2 := by positivity
    have hmul : ε * ((1 - ε / 4) * b ^ 2) - 4 * (a - b) ^ 2 ≤ ε * a ^ 2 := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hε0)
    have hεne : ε ≠ 0 := ne_of_gt hε0
    have hlhs : (ε * ((1 - ε / 4) * b ^ 2) - 4 * (a - b) ^ 2) / ε =
        (1 - ε / 4) * b ^ 2 - (4 / ε) * (a - b) ^ 2 := by
      field_simp [hεne]
    have hrhs : (ε * a ^ 2) / ε = a ^ 2 := by field_simp [hεne]
    linarith
  have hsum :
      (1 - ε / 4) * (∑ S ∈ F, (fourierCoeff g S) ^ 2) -
        (4 / ε) * (∑ S ∈ F, (fourierCoeff f S - fourierCoeff g S) ^ 2) ≤
        ∑ S ∈ F, (fourierCoeff f S) ^ 2 := by
    calc
      (1 - ε / 4) * (∑ S ∈ F, (fourierCoeff g S) ^ 2) -
          (4 / ε) * (∑ S ∈ F, (fourierCoeff f S - fourierCoeff g S) ^ 2)
          = ∑ S ∈ F, ((1 - ε / 4) * (fourierCoeff g S) ^ 2 -
              (4 / ε) * (fourierCoeff f S - fourierCoeff g S) ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ S ∈ F, (fourierCoeff f S) ^ 2 := Finset.sum_le_sum fun S _ => hpt S
  have hsub :
      ∑ S ∈ F, (fourierCoeff f S - fourierCoeff g S) ^ 2 ≤
        ∑ S : Finset (Fin n), (fourierCoeff f S - fourierCoeff g S) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg _
  have hdiffF : ∑ S ∈ F, (fourierCoeff f S - fourierCoeff g S) ^ 2 ≤ ε ^ 2 / 16 :=
    le_trans hsub hdiff
  have h1 : (1 - ε / 4) * (1 - ε / 2) ≤ (1 - ε / 4) * ∑ S ∈ F, (fourierCoeff g S) ^ 2 :=
    mul_le_mul_of_nonneg_left hconc (by linarith)
  have h2 : (4 / ε) * (∑ S ∈ F, (fourierCoeff f S - fourierCoeff g S) ^ 2) ≤ ε / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hdiffF (by positivity : (0 : ℝ) ≤ 4 / ε)
    have hsimp : (4 / ε) * (ε ^ 2 / 16) = ε / 4 := by
      have hεne : ε ≠ 0 := ne_of_gt hε0
      field_simp [hεne]
      ring
    linarith
  nlinarith

private lemma evalTerm_iff {n : ℕ} (term : List (Fin n × Bool)) (x : Fin n → Bool) :
    evalTerm term x = true ↔ ∀ p ∈ term, x p.1 = p.2 := by
  simp [evalTerm]

private lemma term_sat_card_le {n : ℕ} (term : List (Fin n × Bool)) :
    ((Finset.univ.filter fun x : Fin n → Bool => evalTerm term x = true).card : ℝ) *
      (2 : ℝ) ^ (term.map Prod.fst).toFinset.card ≤ (2 : ℝ) ^ n := by
  set V : Finset (Fin n) := (term.map Prod.fst).toFinset
  set A : Finset (Fin n → Bool) := Finset.univ.filter fun x => evalTerm term x = true
  by_cases hA : A.Nonempty
  · rcases hA with ⟨x₀, hx₀⟩
    have hx₀_eval : ∀ p ∈ term, x₀ p.1 = p.2 := (evalTerm_iff term x₀).mp (Finset.mem_filter.mp hx₀).2
    have hfix : ∀ x ∈ A, ∀ i ∈ V, x i = x₀ i := by
      intro x hx i hi
      have hx_eval : ∀ p ∈ term, x p.1 = p.2 := (evalTerm_iff term x).mp (Finset.mem_filter.mp hx).2
      have hmem : i ∈ term.map Prod.fst := List.mem_toFinset.mp hi
      rcases List.mem_map.mp hmem with ⟨⟨j, b⟩, hjb, rfl⟩
      rw [hx_eval ⟨j, b⟩ hjb, hx₀_eval ⟨j, b⟩ hjb]
    have hinj : Set.InjOn (fun (x : Fin n → Bool) (i : {j : Fin n // j ∉ V}) => x i.1) (A : Set _) := by
      intro x hx y hy hxy
      funext i
      by_cases hi : i ∈ V
      · rw [hfix x hx i hi, hfix y hy i hi]
      · exact congrFun hxy ⟨i, hi⟩
    have hcard_nat : A.card ≤ Fintype.card ({j : Fin n // j ∉ V} → Bool) := by
      calc
        A.card = (A.image (fun (x : Fin n → Bool) (i : {j : Fin n // j ∉ V}) => x i.1)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ({j : Fin n // j ∉ V} → Bool) := Finset.card_le_univ _
    have hsub_card : Fintype.card {j : Fin n // j ∉ V} = n - V.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hcard_pow : A.card ≤ 2 ^ (n - V.card) := by
      simpa [Fintype.card_fun, Fintype.card_bool, hsub_card] using hcard_nat
    have hVle : V.card ≤ n := by
      calc
        V.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ V
        _ = n := Fintype.card_fin n
    have hnat : A.card * 2 ^ V.card ≤ 2 ^ n := by
      calc
        A.card * 2 ^ V.card ≤ 2 ^ (n - V.card) * 2 ^ V.card :=
          Nat.mul_le_mul_right _ hcard_pow
        _ = 2 ^ (n - V.card + V.card) := (pow_add 2 _ _).symm
        _ = 2 ^ n := by rw [Nat.sub_add_cancel hVle]
    exact_mod_cast hnat
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    rw [hA, Finset.card_empty]
    simp only [Nat.cast_zero, zero_mul]
    positivity

private lemma fourierCoeff_const {n : ℕ} (b : Bool) :
    (fourierCoeff (fun _ : Fin n → Bool => b) ∅) ^ 2 = 1 := by
  have h : fourierCoeff (fun _ : Fin n → Bool => b) ∅ = pmOne b := by
    unfold OMA.S_mansour_conjecture.fourierCoeff
    simp only [walshChar, Finset.prod_empty, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [h, pmOne_sq]

private lemma fourierCoeff_single_term_zero {n : ℕ} (term : List (Fin n × Bool))
    (S : Finset (Fin n)) (hS : ¬ S ⊆ (term.map Prod.fst).toFinset) :
    fourierCoeff (evalDNF [term]) S = 0 := by
  obtain ⟨i₀, hi₀S, hi₀V⟩ := Finset.not_subset.mp hS
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x i₀ (!x i₀)
  have hflip_inv : Function.Involutive flip := by
    intro x
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hterm_inv : ∀ x, evalDNF [term] (flip x) = evalDNF [term] x := by
    intro x
    simp only [evalDNF, List.any_cons, List.any_nil, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    rw [evalTerm_iff, evalTerm_iff]
    constructor <;> intro h p hp
    · have hne : p.1 ≠ i₀ := fun heq => hi₀V (List.mem_toFinset.mpr (heq ▸ List.mem_map_of_mem hp))
      simpa [flip, hne] using h p hp
    · have hne : p.1 ≠ i₀ := fun heq => hi₀V (List.mem_toFinset.mpr (heq ▸ List.mem_map_of_mem hp))
      simpa [flip, hne] using h p hp
  have hchar_neg : ∀ x, walshChar S (flip x) = - walshChar S x := by
    intro x
    simp only [walshChar]
    rw [← Finset.mul_prod_erase _ _ hi₀S, ← Finset.mul_prod_erase _ _ hi₀S]
    have hrest :
        ∏ i ∈ S.erase i₀, pmOne (flip x i) = ∏ i ∈ S.erase i₀, pmOne (x i) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [flip, hne]
    have hhead : pmOne (flip x i₀) = - pmOne (x i₀) := by
      simp only [flip, Function.update_self]
      cases x i₀ <;> norm_num [pmOne]
    rw [hrest, hhead, neg_mul]
  have hsum_eq :
      ∑ x : Fin n → Bool, pmOne (evalDNF [term] x) * walshChar S x =
        ∑ x : Fin n → Bool, -(pmOne (evalDNF [term] x) * walshChar S x) := by
    calc
      ∑ x : Fin n → Bool, pmOne (evalDNF [term] x) * walshChar S x
          = ∑ x : Fin n → Bool, pmOne (evalDNF [term] (flip x)) * walshChar S (flip x) :=
            (Equiv.sum_comp hflip_inv.toPerm _).symm
      _ = ∑ x : Fin n → Bool, -(pmOne (evalDNF [term] x) * walshChar S x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hterm_inv, hchar_neg, mul_neg]
  rw [Finset.sum_neg_distrib] at hsum_eq
  have hzero : ∑ x : Fin n → Bool, pmOne (evalDNF [term] x) * walshChar S x = 0 := by linarith
  unfold OMA.S_mansour_conjecture.fourierCoeff
  rw [hzero, zero_div]

private lemma dedup_term_nodup_vars {n : ℕ} (term : List (Fin n × Bool))
    (hsat : ∃ x : Fin n → Bool, evalTerm term x = true) :
    (term.dedup.map Prod.fst).Nodup ∧ term.dedup.length = (term.map Prod.fst).toFinset.card ∧
      ∀ x, evalTerm term.dedup x = evalTerm term x := by
  rcases hsat with ⟨x₀, hx₀⟩
  have hx₀' := (evalTerm_iff term x₀).mp hx₀
  have hnodup_map : (term.dedup.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_dedup term)]
    intro p hp q hq heq
    have hp' : p ∈ term := List.mem_dedup.mp hp
    have hq' : q ∈ term := List.mem_dedup.mp hq
    exact Prod.ext heq (by rw [← hx₀' p hp', ← hx₀' q hq', heq])
  have htoFinset : (term.dedup.map Prod.fst).toFinset = (term.map Prod.fst).toFinset := by
    ext i
    simp [List.mem_dedup]
  have hlen : term.dedup.length = (term.map Prod.fst).toFinset.card := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup_map, List.length_map]
  have heval : ∀ x, evalTerm term.dedup x = evalTerm term x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [evalTerm_iff, List.mem_dedup]
  exact ⟨hnodup_map, hlen, heval⟩

private lemma union_bound_wide_terms {n : ℕ} (W : ℕ) (L : List (List (Fin n × Bool))) :
    ((Finset.univ.filter fun x : Fin n → Bool =>
        ∃ u ∈ L, W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true).card : ℝ) *
      (2 : ℝ) ^ W ≤ (L.length : ℝ) * (2 : ℝ) ^ n := by
  induction L with
  | nil => simp
  | cons u rest ih =>
    have hsub_u :
        (Finset.univ.filter fun x : Fin n → Bool =>
          ∃ v ∈ u :: rest, W < (v.map Prod.fst).toFinset.card ∧ evalTerm v x = true) ⊆
        (Finset.univ.filter fun x : Fin n → Bool =>
          W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true) ∪
        (Finset.univ.filter fun x : Fin n → Bool =>
          ∃ v ∈ rest, W < (v.map Prod.fst).toFinset.card ∧ evalTerm v x = true) := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨v, hv, hW, hev⟩
      rw [Finset.mem_union]
      rcases List.mem_cons.mp hv with rfl | hvr
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW, hev⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvr, hW, hev⟩)
    have hcard_u :
        ((Finset.univ.filter fun x : Fin n → Bool =>
          W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true).card : ℝ) *
          (2 : ℝ) ^ W ≤ (2 : ℝ) ^ n := by
      by_cases hWide : W < (u.map Prod.fst).toFinset.card
      · have hpow : (2 : ℝ) ^ W ≤ (2 : ℝ) ^ (u.map Prod.fst).toFinset.card :=
          pow_le_pow_right₀ (by norm_num) (le_of_lt hWide)
        have hfilt :
            (Finset.univ.filter fun x : Fin n → Bool =>
              W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true) =
            (Finset.univ.filter fun x : Fin n → Bool => evalTerm u x = true) := by
          ext x; simp [hWide]
        rw [hfilt]
        exact le_trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
          (term_sat_card_le u)
      · have hemp :
            (Finset.univ.filter fun x : Fin n → Bool =>
              W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true) = ∅ := by
          ext x; simp [hWide]
        rw [hemp, Finset.card_empty]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have hle_card :
        ((Finset.univ.filter fun x : Fin n → Bool =>
          ∃ v ∈ u :: rest, W < (v.map Prod.fst).toFinset.card ∧ evalTerm v x = true).card : ℝ) ≤
        ((Finset.univ.filter fun x : Fin n → Bool =>
          W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true).card : ℝ) +
        ((Finset.univ.filter fun x : Fin n → Bool =>
          ∃ v ∈ rest, W < (v.map Prod.fst).toFinset.card ∧ evalTerm v x = true).card : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _))
    have hmul := mul_le_mul_of_nonneg_right hle_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ W)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma list_filter_add_not {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun u => !p u)).length = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    cases h : p a <;> simp [h] <;> omega

private lemma iterated_truncate {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ m : ℕ, ∀ L : List (List (Fin n × Bool)), L.length ≤ m → 1 ≤ L.length →
      ∃ L' : List (List (Fin n × Bool)),
        L'.length ≤ L.length ∧
        (∀ u ∈ L', (u.map Prod.fst).Nodup ∧
          u.length ≤ Nat.clog 2 (Nat.ceil (128 * (L'.length : ℝ) ^ 2 / ε ^ 2))) ∧
        ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L' x).card : ℝ) /
          (2 : ℝ) ^ n ≤
          if L'.length = 0 then (ε ^ 2 / 128) * (2 - 1 / (L.length : ℝ))
          else (ε ^ 2 / 128) * (1 / (L'.length : ℝ) - 1 / (L.length : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro L hle hpos
    omega
  | succ m ih =>
    intro L hle hpos
    set k : ℕ := L.length
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos
    set W : ℕ := Nat.clog 2 (Nat.ceil (128 * (k : ℝ) ^ 2 / ε ^ 2))
    have hpow_nat : Nat.ceil (128 * (k : ℝ) ^ 2 / ε ^ 2) ≤ 2 ^ W :=
      Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (128 * (k : ℝ) ^ 2 / ε ^ 2))
    have h2W_ge : 128 * (k : ℝ) ^ 2 / ε ^ 2 ≤ (2 : ℝ) ^ W :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hpow_nat)
    let keep : List (Fin n × Bool) → Bool := fun u =>
      decide ((u.map Prod.fst).toFinset.card ≤ W ∧ ∃ x : Fin n → Bool, evalTerm u x = true)
    let L₁ : List (List (Fin n × Bool)) := (L.filter keep).map List.dedup
    have hL₁_len : L₁.length = (L.filter keep).length := List.length_map _
    have hL₁_le : L₁.length ≤ k := hL₁_len ▸ List.length_filter_le keep L
    -- One-step disagreement set is covered by dropped terms `(L.filter (fun u => !keep u))`
    have hstep_sub :
        (Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x) ⊆
        (Finset.univ.filter fun x : Fin n → Bool =>
          ∃ u ∈ L.filter (fun u => !keep u),
            W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true) := by
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2
      have hnot_rev : evalDNF L₁ x = true → evalDNF L x = true := by
        intro hx'
        simp only [evalDNF, List.any_eq_true] at hx' ⊢
        rcases hx' with ⟨v, hv, hveval⟩
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have huf := List.mem_filter.mp hu
        have hsat : ∃ y, evalTerm u y = true := (of_decide_eq_true huf.2).2
        have hded := (dedup_term_nodup_vars u hsat).2.2 x
        exact ⟨u, huf.1, hded ▸ hveval⟩
      have htx : evalDNF L x = true := by
        cases h1x : evalDNF L x <;> cases h2x : evalDNF L₁ x
        · exact (hne (h1x.trans h2x.symm)).elim
        · exact (Bool.false_ne_true (h1x.symm.trans (hnot_rev h2x))).elim
        · rfl
        · exact (hne (h1x.trans h2x.symm)).elim
      have htx' : evalDNF L₁ x = false := by
        cases h2x : evalDNF L₁ x
        · rfl
        · exact (hne (htx.trans h2x.symm)).elim
      simp only [evalDNF, List.any_eq_true] at htx
      rcases htx with ⟨u, hu, hueval⟩
      have hkeep_false : keep u = false := by
        by_contra hktrue
        have hk' : keep u = true := by cases hk : keep u <;> simp_all
        have hmem' : u.dedup ∈ L₁ := List.mem_map_of_mem (List.mem_filter.mpr ⟨hu, hk'⟩)
        have hded := (dedup_term_nodup_vars u ⟨x, hueval⟩).2.2 x
        have htrue' : evalDNF L₁ x = true := by
          simp only [evalDNF, List.any_eq_true]
          exact ⟨u.dedup, hmem', hded.trans hueval⟩
        exact Bool.false_ne_true (htx'.symm.trans htrue')
      have hwide : W < (u.map Prod.fst).toFinset.card := by
        by_contra hleW
        push Not at hleW
        have hk' : keep u = true := decide_eq_true ⟨hleW, ⟨x, hueval⟩⟩
        exact Bool.false_ne_true (hkeep_false.symm.trans hk')
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, ?_, hwide, hueval⟩
      exact List.mem_filter.mpr ⟨hu, by simp [hkeep_false]⟩
    have hdrop_len : (L.filter (fun u => !keep u)).length = k - L₁.length := by
      have hsum := list_filter_add_not keep L
      omega
    have hstep_prob :
        ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) /
          (2 : ℝ) ^ n ≤
          ((k - L₁.length : ℕ) : ℝ) * (ε ^ 2 / (128 * (k : ℝ) ^ 2)) := by
      have hcard_le :
          ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) *
            (2 : ℝ) ^ W ≤ ((k - L₁.length : ℕ) : ℝ) * (2 : ℝ) ^ n := by
        have h1 :
            ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) ≤
            ((Finset.univ.filter fun x : Fin n → Bool =>
              ∃ u ∈ L.filter (fun u => !keep u),
                W < (u.map Prod.fst).toFinset.card ∧ evalTerm u x = true).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hstep_sub
        have h2 := union_bound_wide_terms W (L.filter (fun u => !keep u))
        rw [hdrop_len] at h2
        exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ W)) h2
      have hfrac1 :
          ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) /
            (2 : ℝ) ^ n ≤ ((k - L₁.length : ℕ) : ℝ) / (2 : ℝ) ^ W := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hcard_le
      have hinv : (1 : ℝ) / (2 : ℝ) ^ W ≤ ε ^ 2 / (128 * (k : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left h2W_ge (by positivity : (0 : ℝ) ≤ ε ^ 2)
        have hεne : ε ≠ 0 := ne_of_gt hε
        have hsimp : ε ^ 2 * (128 * (k : ℝ) ^ 2 / ε ^ 2) = 128 * (k : ℝ) ^ 2 := by
          field_simp [hεne]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (k - L₁.length))
      have heq : ((k - L₁.length : ℕ) : ℝ) * (1 / (2 : ℝ) ^ W) =
          ((k - L₁.length : ℕ) : ℝ) / (2 : ℝ) ^ W := by ring
      linarith
    -- Branch on `L₁.length`: equal to `k`, equal to `0`, or strictly between `1` and `k`
    by_cases heq_k : L₁.length = k
    · refine ⟨L₁, hL₁_le, ?_, ?_⟩
      · intro u hu
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        have hvp := of_decide_eq_true (List.mem_filter.mp hv).2
        have hdd := dedup_term_nodup_vars v hvp.2
        refine ⟨hdd.1, ?_⟩
        rw [heq_k]
        exact hdd.2.1 ▸ hvp.1
      · have hk_ne0 : k ≠ 0 := by omega
        rw [heq_k, if_neg hk_ne0, sub_self, mul_zero]
        have hzero : k - L₁.length = 0 := by omega
        simpa [hzero] using hstep_prob
    · by_cases hzero_L₁ : L₁.length = 0
      · refine ⟨L₁, hL₁_le, ?_, ?_⟩
        · intro u hu
          have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero hzero_L₁
          simp [hnil] at hu
        · simp only [hzero_L₁, ↓reduceIte]
          have hsub0 : k - L₁.length = k := by omega
          rw [hsub0] at hstep_prob
          have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have hsimp : (k : ℝ) * (ε ^ 2 / (128 * (k : ℝ) ^ 2)) =
              (ε ^ 2 / 128) * (1 / (k : ℝ)) := by
            field_simp [hkne]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
          have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 2 - 1 / (k : ℝ) := by
            have : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
            linarith
          have hmono := mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ ε ^ 2 / 128)
          linarith
      · have hL₁_pos : 1 ≤ L₁.length := Nat.pos_of_ne_zero hzero_L₁
        have hL₁_lt_m : L₁.length ≤ m := by omega
        obtain ⟨L', hL'le, hL'clean, hL'prob⟩ := ih L₁ hL₁_lt_m hL₁_pos
        refine ⟨L', le_trans hL'le hL₁_le, hL'clean, ?_⟩
        -- Triangle inequality on disagreement indicator sets
        have htri_sub :
            (Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L' x) ⊆
            (Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x) ∪
            (Finset.univ.filter fun x : Fin n → Bool => evalDNF L₁ x ≠ evalDNF L' x) := by
          intro x hx
          have hne := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_union]
          by_cases h1 : evalDNF L x = evalDNF L₁ x
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hne⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        have htri :
            ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L' x).card : ℝ) /
              (2 : ℝ) ^ n ≤
            ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) /
              (2 : ℝ) ^ n +
            ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L₁ x ≠ evalDNF L' x).card : ℝ) /
              (2 : ℝ) ^ n := by
          have hcard :
              ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L' x).card : ℝ) ≤
              ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L x ≠ evalDNF L₁ x).card : ℝ) +
              ((Finset.univ.filter fun x : Fin n → Bool => evalDNF L₁ x ≠ evalDNF L' x).card : ℝ) := by
            exact_mod_cast (le_trans (Finset.card_le_card htri_sub) (Finset.card_union_le _ _))
          rw [← add_div]
          exact div_le_div_of_nonneg_right hcard (by positivity)
        have hstep_tel :
            ((k - L₁.length : ℕ) : ℝ) * (ε ^ 2 / (128 * (k : ℝ) ^ 2)) ≤
              (ε ^ 2 / 128) * (1 / (L₁.length : ℝ) - 1 / (k : ℝ)) := by
          have hk1_pos : (0 : ℝ) < (L₁.length : ℝ) := by exact_mod_cast hL₁_pos
          have hk1_le : (L₁.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hL₁_le
          have hsub_cast : ((k - L₁.length : ℕ) : ℝ) = (k : ℝ) - (L₁.length : ℝ) :=
            Nat.cast_sub hL₁_le
          rw [hsub_cast]
          have hfrac_le :
              ((k : ℝ) - (L₁.length : ℝ)) / ((k : ℝ) ^ 2) ≤
                1 / (L₁.length : ℝ) - 1 / (k : ℝ) := by
            have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
            have hk1ne : (L₁.length : ℝ) ≠ 0 := ne_of_gt hk1_pos
            have hrhs : 1 / (L₁.length : ℝ) - 1 / (k : ℝ) =
                ((k : ℝ) - (L₁.length : ℝ)) / ((k : ℝ) * (L₁.length : ℝ)) := by
              field_simp [hkne, hk1ne]
            rw [hrhs]
            exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
          have hmul := mul_le_mul_of_nonneg_left hfrac_le (by positivity : (0 : ℝ) ≤ ε ^ 2 / 128)
          have hlhs : ((k : ℝ) - (L₁.length : ℝ)) * (ε ^ 2 / (128 * (k : ℝ) ^ 2)) =
              (ε ^ 2 / 128) * (((k : ℝ) - (L₁.length : ℝ)) / (k : ℝ) ^ 2) := by ring
          linarith
        by_cases hL'0 : L'.length = 0
        · simp only [hL'0, ↓reduceIte] at hL'prob ⊢
          linarith
        · simp only [hL'0, ↓reduceIte] at hL'prob ⊢
          linarith

/-- Degree concentration for bounded-width DNFs (Linial-Mansour-Nisan / switching lemma):
for every `δ ∈ (0, 1)`, there exists `C > 0` such that every variable-deduplicated DNF of
term width at most `w ≥ 1` has at least `1 - δ` of its Fourier weight on characters of
degree at most `⌈C w⌉`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n w : ℕ) (terms : List (List (Fin n × Bool))),
        1 ≤ w →
        (∀ u ∈ terms, 1 ≤ u.length ∧ u.length ≤ w ∧ (u.map Prod.fst).Nodup) →
        1 - δ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card ≤ Nat.ceil (C * (w : ℝ))), (fourierCoeff (evalDNF terms) S) ^ 2

/-- Fourier sparsity for width-bounded, degree-concentrated DNFs: for every `ε ∈ (0, 1)` and
`C > 0`, there exists `c > 0` such that every variable-deduplicated DNF with `t ≥ 2` terms,
term widths at most `W = max 1 ⌈log₂ ⌈128 t² / (2 ε)²⌉⌉`, and at least `1 - ε / 2` Fourier
weight on degrees at most `⌈C W⌉` concentrates at least `1 - ε` of its Fourier weight on at
most `t ^ c` characters. -/
def H2 : Prop :=
  ∀ (ε C : ℝ), 0 < ε → ε < 1 → 0 < C →
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (terms : List (List (Fin n × Bool))),
        2 ≤ terms.length →
        let W := max 1 (Nat.clog 2 (Nat.ceil (128 * (terms.length : ℝ) ^ 2 / (2 * ε) ^ 2)))
        (∀ u ∈ terms, 1 ≤ u.length ∧ u.length ≤ W ∧ (u.map Prod.fst).Nodup) →
        1 - ε / 2 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card ≤ Nat.ceil (C * (W : ℝ))), (fourierCoeff (evalDNF terms) S) ^ 2 →
        ∃ F : Finset (Finset (Fin n)),
          (F.card : ℝ) ≤ (terms.length : ℝ) ^ c ∧
          1 - ε ≤ ∑ S ∈ F, (fourierCoeff (evalDNF terms) S) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mansour_conjecture.main := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, by norm_num, fun n terms _ => ?_⟩
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · simp only [Finset.sum_empty]
      linarith
  · push Not at hε1
    have hε4_pos : 0 < ε / 4 := by linarith
    have hε4_lt1 : ε / 4 < 1 := by linarith
    have hε2_pos : 0 < ε / 2 := by linarith
    have hε2_lt1 : ε / 2 < 1 := by linarith
    obtain ⟨C, hC, H1_bound⟩ := h1 (ε / 4) hε4_pos hε4_lt1
    obtain ⟨c₂, hc₂, H2_bound⟩ := h2 (ε / 2) C hε2_pos hε2_lt1 hC
    let K : ℕ := Nat.clog 2 (Nat.ceil (260 / ε ^ 2))
    have hK : 260 / ε ^ 2 ≤ (2 : ℝ) ^ K :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _)
    let c : ℝ := max c₂ (K : ℝ)
    have hc_pos : 0 < c := lt_of_lt_of_le hc₂ (le_max_left _ _)
    refine ⟨c, hc_pos, fun n terms ht => ?_⟩
    set t : ℕ := terms.length
    have ht_pos : 1 ≤ t := by omega
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    obtain ⟨terms', hlen_le, hclean_tr, hprob_tr⟩ := iterated_truncate hε t terms le_rfl ht_pos
    have hprob_le :
        ((Finset.univ.filter fun x : Fin n → Bool =>
            evalDNF terms x ≠ evalDNF terms' x).card : ℝ) / (2 : ℝ) ^ n ≤ ε ^ 2 / 64 := by
      have hterm_le :
          (if terms'.length = 0 then (ε ^ 2 / 128) * (2 - 1 / (t : ℝ))
           else (ε ^ 2 / 128) * (1 / (terms'.length : ℝ) - 1 / (t : ℝ))) ≤ ε ^ 2 / 64 := by
        by_cases h0 : terms'.length = 0
        · simp only [h0, ↓reduceIte]
          have hinv_nn : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
          have : 2 - 1 / (t : ℝ) ≤ 2 := by linarith
          nlinarith [show (0 : ℝ) ≤ ε ^ 2 / 128 by positivity]
        · simp only [h0, ↓reduceIte]
          have hpos' : (1 : ℝ) ≤ (terms'.length : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero h0
          have hinv1 : 1 / (terms'.length : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpos'
          have hinv2 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
          have : 1 / (terms'.length : ℝ) - 1 / (t : ℝ) ≤ 2 := by linarith
          nlinarith [show (0 : ℝ) ≤ ε ^ 2 / 128 by positivity]
      exact le_trans hprob_tr hterm_le
    have hparseval_bound :
        ∑ S : Finset (Fin n),
          (fourierCoeff (evalDNF terms) S - fourierCoeff (evalDNF terms') S) ^ 2 ≤ ε ^ 2 / 16 := by
      rw [parseval_sub]
      have hrew :
          4 * ((Finset.univ.filter fun x : Fin n → Bool =>
              evalDNF terms x ≠ evalDNF terms' x).card : ℝ) / (2 : ℝ) ^ n =
          4 * (((Finset.univ.filter fun x : Fin n → Bool =>
              evalDNF terms x ≠ evalDNF terms' x).card : ℝ) / (2 : ℝ) ^ n) := by ring
      rw [hrew]
      linarith
    suffices hcore :
        ∃ F : Finset (Finset (Fin n)),
          (F.card : ℝ) ≤ (t : ℝ) ^ c ∧
          1 - ε / 2 ≤ ∑ S ∈ F, (fourierCoeff (evalDNF terms') S) ^ 2 by
      rcases hcore with ⟨F, hFcard, hFconc⟩
      exact ⟨F, hFcard, l2_transfer hε hε1 hparseval_bound hFconc⟩
    have hone_le_tc : (1 : ℝ) ≤ (t : ℝ) ^ c :=
      Real.one_le_rpow (by linarith) (le_of_lt hc_pos)
    by_cases hemp_mem : ([] : List (Fin n × Bool)) ∈ terms'
    · refine ⟨{∅}, ?_, ?_⟩
      · simpa using hone_le_tc
      · have hconst : evalDNF terms' = fun _ => true := by
          funext x
          simp only [evalDNF, List.any_eq_true]
          exact ⟨[], hemp_mem, by simp [evalTerm]⟩
        rw [hconst, Finset.sum_singleton, fourierCoeff_const]
        linarith
    cases hterms' : terms' with
    | nil =>
      refine ⟨{∅}, ?_, ?_⟩
      · simpa using hone_le_tc
      · have hconst : evalDNF ([] : List (List (Fin n × Bool))) = fun _ => false := by
          funext x; simp [evalDNF]
        rw [hconst, Finset.sum_singleton, fourierCoeff_const]
        linarith
    | cons u₀ rest =>
      cases rest with
      | nil =>
        have hu₀_clean := hclean_tr u₀ (by rw [hterms']; exact List.mem_cons_self)
        have hlen1 : terms'.length = 1 := by rw [hterms']; rfl
        set M₁ : ℕ := Nat.ceil (128 * (1 : ℝ) ^ 2 / ε ^ 2)
        set W₁ : ℕ := Nat.clog 2 M₁
        have hu₀_le : u₀.length ≤ W₁ := by
          simpa [hlen1, M₁, W₁] using hu₀_clean.2
        have hVcard : (u₀.map Prod.fst).toFinset.card = u₀.length := by
          rw [List.toFinset_card_of_nodup hu₀_clean.1, List.length_map]
        let F : Finset (Finset (Fin n)) := (u₀.map Prod.fst).toFinset.powerset
        refine ⟨F, ?_, ?_⟩
        · have hM₁_pos : 1 ≤ M₁ := by
            have hge : 128 * (1 : ℝ) ^ 2 / ε ^ 2 ≤ (M₁ : ℝ) := Nat.le_ceil _
            have hpos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le (by positivity) hge
            exact_mod_cast (show (0 : ℕ) < M₁ by exact_mod_cast hpos)
          have h2W₁_le : (2 : ℝ) ^ W₁ ≤ 2 * (M₁ : ℝ) := by
            by_cases hW0 : W₁ = 0
            · rw [hW0, pow_zero]
              have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
              linarith
            · have hWlt : 2 ^ (W₁ - 1) < M₁ :=
                Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by
                  by_contra hle
                  have hM1 : M₁ = 1 := by omega
                  simp [W₁, hM1] at hW0)
              have hnat : 2 ^ W₁ ≤ 2 * M₁ := by
                calc
                  2 ^ W₁ = 2 * 2 ^ (W₁ - 1) := by
                    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hW0), pow_succ']
                  _ ≤ 2 * M₁ := Nat.mul_le_mul_left 2 (le_of_lt hWlt)
              exact_mod_cast hnat
          have hM₁_lt : (M₁ : ℝ) < 128 / ε ^ 2 + 1 := by
            simpa [M₁] using Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 128 * (1 : ℝ) ^ 2 / ε ^ 2 by positivity)
          have h1_le : (1 : ℝ) ≤ 1 / ε ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          have h2W₁_bound : (2 : ℝ) ^ W₁ ≤ 260 / ε ^ 2 := by
            linarith [show 2 * (128 / ε ^ 2 + 1) = 256 / ε ^ 2 + 2 by ring,
                      show 260 / ε ^ 2 = 256 / ε ^ 2 + 4 * (1 / ε ^ 2) by ring]
          have h2K_le : (2 : ℝ) ^ K ≤ (t : ℝ) ^ c := by
            have htK : (2 : ℝ) ^ K ≤ (t : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) ht_real K
            have hpow : (t : ℝ) ^ K = (t : ℝ) ^ (K : ℝ) := (Real.rpow_natCast _ _).symm
            have hrc : (t : ℝ) ^ (K : ℝ) ≤ (t : ℝ) ^ c :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
            linarith
          have hFcard : (F.card : ℝ) ≤ (2 : ℝ) ^ W₁ := by
            simp only [F, Finset.card_powerset, hVcard, Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) hu₀_le
          exact le_trans hFcard (le_trans h2W₁_bound (le_trans hK h2K_le))
        · have hfull :
              ∑ S ∈ F, (fourierCoeff (evalDNF [u₀]) S) ^ 2 =
                ∑ S : Finset (Fin n), (fourierCoeff (evalDNF [u₀]) S) ^ 2 := by
            refine Finset.sum_subset (Finset.subset_univ F) fun S _ hSF => ?_
            have hnsub : ¬ S ⊆ (u₀.map Prod.fst).toFinset := by
              simp [F, Finset.mem_powerset] at hSF
              exact hSF
            rw [fourierCoeff_single_term_zero u₀ S hnsub]
            norm_num
          rw [hfull, parseval]
          linarith
      | cons u₁ rest2 =>
        have hlen2 : 2 ≤ terms'.length := by rw [hterms']; simp
        have hpos_all : ∀ u ∈ terms', 1 ≤ u.length := by
          intro u hu
          have hne_nil : u ≠ [] := fun h => hemp_mem (h ▸ hu)
          exact Nat.pos_of_ne_zero ((List.length_pos_iff.mpr hne_nil).ne')
        let W : ℕ :=
          max 1 (Nat.clog 2 (Nat.ceil (128 * (terms'.length : ℝ) ^ 2 / (2 * (ε / 2)) ^ 2)))
        have hW1 : 1 ≤ W := le_max_left _ _
        have htwo : 2 * (ε / 2) = ε := by ring
        have hclean_W : ∀ u ∈ terms', 1 ≤ u.length ∧ u.length ≤ W ∧ (u.map Prod.fst).Nodup := by
          intro u hu
          refine ⟨hpos_all u hu, ?_, (hclean_tr u hu).1⟩
          have hle_clog : u.length ≤
              Nat.clog 2 (Nat.ceil (128 * (terms'.length : ℝ) ^ 2 / (2 * (ε / 2)) ^ 2)) := by
            rw [htwo]
            exact (hclean_tr u hu).2
          exact le_trans hle_clog (le_max_right _ _)
        have hdeg :
            1 - (ε / 2) / 2 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
              S.card ≤ Nat.ceil (C * (W : ℝ))), (fourierCoeff (evalDNF terms') S) ^ 2 := by
          have h1w := H1_bound n W terms' hW1 hclean_W
          linarith
        obtain ⟨F, hFcard, hFconc⟩ := H2_bound n terms' hlen2 hclean_W hdeg
        have hle1 : (terms'.length : ℝ) ^ c₂ ≤ (t : ℝ) ^ c₂ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlen_le) (le_of_lt hc₂)
        have hle2 : (t : ℝ) ^ c₂ ≤ (t : ℝ) ^ c :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
        rw [← hterms']
        exact ⟨F, le_trans hFcard (le_trans hle1 hle2), hFconc⟩

end OMA.R_mansour_conjecture_R1
