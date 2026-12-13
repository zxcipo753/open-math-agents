import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1
import Mathlib

/-!
# A range test for two samplers with overlapping supports

Even a small intersection of the supports can carry a large fraction of the
second sampler's mass. Control that concentration by the sum of squares of
its fiber sizes. A range test for the first sampler then gives a uniform
acceptance gap. The certificate is a marked seed, with the marker accounting
for the extra bit in the monomial witness convention.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2

open ComplexityTheory Turing BitstringEncoding Finset

/-- Two efficient samplers with a bound on overlap times collision count.
Every efficient test has a one-sided acceptance gap below half at arbitrarily
large lengths. Neither injectivity nor disjointness is required. -/
def H1 : Prop :=
  ∃ A B : List Bool → List Bool, IsPolyTime A ∧ IsPolyTime B ∧
    (∀ x, (A x).length = x.length) ∧ (∀ x, (B x).length = x.length) ∧
    (∃ N : ℕ, ∀ n ≥ N,
      let a := fun s : Fin n → Bool => A (List.ofFn s)
      let b := fun s : Fin n → Bool => B (List.ofFn s)
      let U := univ.image a
      let V := univ.image b
      4 * (U ∩ V).card * (∑ y ∈ V, (univ.filter fun s => b s = y).card ^ 2) ≤
        (2 ^ n : ℕ) ^ 2) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * (univ.filter fun s : Fin n → Bool => D (A (List.ofFn s)) = true).card <
        2 * (univ.filter fun s : Fin n → Bool => D (B (List.ofFn s)) = true).card + 2 ^ n

/-- Closure under checking a graph with a marked argument. -/
def H2 : Prop :=
  ∀ A : List Bool → List Bool, IsPolyTime A →
    IsPolyTime (fun p : List Bool × List Bool =>
      p.2.headD false && (A p.2.tail == p.1))

/-- Bound the mass assigned to U using the collision count on the full image. -/
lemma mass_bound {ι : Type} [Fintype ι] (b : ι → List Bool) (U : Finset (List Bool)) :
    (univ.filter fun s => b s ∈ U).card ^ 2 ≤
      (U ∩ univ.image b).card *
        ∑ y ∈ univ.image b, (univ.filter fun s => b s = y).card ^ 2 := by
  classical
  let V := univ.image b
  let f := fun y => (univ.filter fun s => b s = y).card
  have total : (univ.filter fun s => b s ∈ U).card = ∑ y ∈ U ∩ V, f y := by
    rw [show (∑ y ∈ U ∩ V, f y) = (univ.filter fun s => b s ∈ U ∩ V).card from
      sum_card_fiberwise_eq_card_filter univ (U ∩ V) b]
    congr 1
    ext s
    have hs : b s ∈ V := mem_image_of_mem b (mem_univ s)
    simp [hs]
  rw [total]
  calc
    _ ≤ (U ∩ V).card * ∑ y ∈ U ∩ V, f y ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (U ∩ V) (fun _ => (1 : ℕ)) f
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg
      inter_subset_right (fun _ _ _ => Nat.zero_le _))

/-- Convert a time bound in the number of source bits into an actual
polynomial bound in the encoded input length. -/
lemma of_clock (D : List Bool → Bool) (M : TM2ComputableAux Bool Bool) (c : ℕ)
    (h : ∀ x : List Bool, Nonempty (TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (bitEncode x))
      (some (List.map M.outputAlphabet.invFun [D x])) ((x.length + 2) ^ c))) :
    IsPolyTime D := by
  refine ⟨⟨M, (Polynomial.X + 2) ^ c, fun x => ?_⟩⟩
  have len (l : List Bool) : l.length ≤ (bitEncode l).length := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      change l.length + 1 ≤ (bitEncode l).length + 3
      omega
  have run := Classical.choice (h x)
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  change (x.length + 2) ^ c ≤ ((Polynomial.X + 2 : Polynomial ℕ) ^ c).eval (bitEncode x).length
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (len x) 2) c

lemma range_gap (A B : List Bool → List Bool)
    (ha : ∀ x, (A x).length = x.length) (hb : ∀ x, (B x).length = x.length)
    (D : List Bool → Bool) (hd : ∀ x, D x = true ↔ x ∈ Set.range A) (n : ℕ)
    (bound : let a := fun s : Fin n → Bool => A (List.ofFn s)
             let b := fun s : Fin n → Bool => B (List.ofFn s)
             let U := univ.image a
             let V := univ.image b
             4 * (U ∩ V).card * (∑ y ∈ V, (univ.filter fun s => b s = y).card ^ 2) ≤
               (2 ^ n : ℕ) ^ 2) :
    2 * (univ.filter fun s : Fin n → Bool => D (B (List.ofFn s)) = true).card + 2 ^ n ≤
      2 * (univ.filter fun s : Fin n → Bool => D (A (List.ofFn s)) = true).card := by
  let a := fun s : Fin n → Bool => A (List.ofFn s)
  let b := fun s : Fin n → Bool => B (List.ofFn s)
  let U := univ.image a
  have full : (univ.filter fun s => D (a s) = true) = univ :=
    filter_true_of_mem fun s _ => (hd _).mpr ⟨List.ofFn s, rfl⟩
  have sub : (univ.filter fun s => D (b s) = true) ⊆ (univ.filter fun s => b s ∈ U) := by
    intro s hs
    obtain ⟨x, hx⟩ := (hd _).mp (mem_filter.mp hs).2
    have hlen : x.length = n := by rw [← ha x, hx, show b s = B (List.ofFn s) from rfl,
      hb, List.length_ofFn]
    refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ?_⟩
    obtain ⟨t, ht⟩ : ∃ t : Fin n → Bool, List.ofFn t = x := by
      subst n
      exact ⟨x.get, List.ofFn_get x⟩
    exact ⟨t, mem_univ _, by simp only [a, ht, hx]⟩
  have hsq : (2 * (univ.filter fun s => b s ∈ U).card) ^ 2 ≤ (2 ^ n : ℕ) ^ 2 := by
    rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by rfl]
    exact (Nat.mul_le_mul_left 4 (mass_bound b U)).trans (by rw [← mul_assoc]; exact bound)
  have small : 2 * (univ.filter fun s => b s ∈ U).card ≤ 2 ^ n := by
    by_contra! h
    exact (not_lt_of_ge hsq) (Nat.pow_lt_pow_left h (by decide))
  have large : (univ.filter fun s => D (a s) = true).card = 2 ^ n := by rw [full]; simp
  change 2 * (univ.filter fun s => D (b s) = true).card + 2 ^ n ≤
    2 * (univ.filter fun s => D (a s) = true).card
  have := card_le_card sub
  omega

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, B, hA, _, ha, hb, ⟨N, hN⟩, hard⟩ compile
  let R := fun p : List Bool × List Bool => p.2.headD false && (A p.2.tail == p.1)
  let D := fun x : List Bool =>
    if ∃ w : Fin (x.length ^ 1 + 1) → Bool, R (x, List.ofFn w) = true then true else false
  have hd (x : List Bool) : D x = true ↔ x ∈ Set.range A := by
    simp only [D, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨_, eq_of_beq (Bool.and_eq_true_iff.mp hw).2⟩
    · rintro ⟨s, rfl⟩
      rw [ha, pow_one]
      exact ⟨(true :: s).get, by simp [R]⟩
  refine ⟨1, R, compile A hA, ?_, ?_⟩
  · rintro x (_ | ⟨b, s⟩) h
    · simp [R] at h
    · have he : A s = x := eq_of_beq (Bool.and_eq_true_iff.mp h).2
      simp [← he, ha]
  · intro M c
    by_contra! h
    have ht : IsPolyTime D := of_clock D M c h
    obtain ⟨n, hn, htest⟩ := hard D ht N
    exact (not_lt_of_ge (range_gap A B ha hb D hd n (hN n hn))) htest

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2
