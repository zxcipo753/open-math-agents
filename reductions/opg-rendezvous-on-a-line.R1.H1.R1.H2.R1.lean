import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R1

/-!
A finite comparison certificate for the discrete rendezvous bound.

Before the first meeting the first signed walk stays weakly below the
second, since their difference starts at zero and moves by at most two
in even steps. Count these initial prefixes, truncating at the horizon.

For the extremal problem it suffices to count comparisons on a finite
loopless directed graph of sample indices. Repeated words are allowed.
The absence of loops makes each edge have the product law even when
different edges share a vertex. This avoids any rounding of the weights
and any diagonal correction.
-/

namespace OMA.R_opg_rendezvous_on_a_line_R1_H1_R1_H2_R1

open Finset
open scoped ENNReal Classical

noncomputable section

private abbrev Word (n : ℕ) := Fin n → Bool

private def pos {n : ℕ} (u : Word n) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0

private def hit {n : ℕ} (a b : ℤ) (u v : Word n) : ℝ≥0∞ :=
  min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
    ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)

private def prefixes {n : ℕ} (a b : ℤ) (u v : Word n) : ℕ :=
  ((range n).filter fun t => ∀ k ≤ t, a * pos u k ≤ b * pos v k).card

private def comparisons {n : ℕ} (u v : Word n) : ℕ :=
  prefixes 1 1 u v + prefixes 1 (-1) u v +
    prefixes (-1) 1 u v + prefixes (-1) (-1) u v

/-- Discrete first passage expressed as a prefix count for each orientation. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ u v : Word n, ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
    (prefixes a b u v : ℝ≥0∞) = min (n : ℝ≥0∞) (hit a b u v)

/-- A finite extremal inequality involving only unweighted comparisons.
The graph and the horizon may depend on the requested accuracy. -/
def H2 : Prop :=
  ∀ c : ℝ≥0∞, c < 17 / 4 →
    ∃ n m : ℕ, ∃ E : Finset (Fin m × Fin m), E.Nonempty ∧ (∀ e ∈ E, e.1 ≠ e.2) ∧
      ∀ f : Fin m → Word n,
        (E.card : ℝ≥0∞) * c ≤ ∑ e ∈ E, (comparisons (f e.1) (f e.2) : ℝ≥0∞) / 4

variable {X : Type} [Fintype X] {m : ℕ}

private def mass (p : X → ℝ≥0∞) (f : Fin m → X) : ℝ≥0∞ := ∏ k, p (f k)

private lemma total_mass (p : X → ℝ≥0∞) (hp : ∑ x, p x = 1) :
    ∑ f : Fin m → X, mass p f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => X) (fun _ x => p x)]
  simp [hp]

private lemma two_coords (p : X → ℝ≥0∞) (hp : ∑ x, p x = 1)
    {i j : Fin m} (hij : i ≠ j) (g h : X → ℝ≥0∞) :
    ∑ f : Fin m → X, mass p f * g (f i) * h (f j) =
      (∑ x, p x * g x) * (∑ y, p y * h y) := by
  let w (k : Fin m) (x : X) :=
    p x * (if k = i then g x else 1) * (if k = j then h x else 1)
  have hw (k : Fin m) : (∑ x, w k x) =
      (if k = i then ∑ x, p x * g x else 1) *
      (if k = j then ∑ x, p x * h x else 1) := by
    by_cases hi : k = i
    · subst k
      simp [w, hij]
    by_cases hj : k = j
    · subst k
      simp [w, hi]
    simp [w, hi, hj, hp]
  calc
    _ = ∑ f : Fin m → X, ∏ k, w k (f k) := by
      apply sum_congr rfl
      intro f _
      simp only [w, prod_mul_distrib, mass, Fintype.prod_ite_eq']
    _ = ∏ k, ∑ x, w k x := (Fintype.prod_sum (κ := fun _ : Fin m => X) w).symm
    _ = _ := by
      simp_rw [hw]
      rw [prod_mul_distrib]
      simp

private lemma edge_mean (p : X → ℝ≥0∞) (hp : ∑ x, p x = 1)
    {i j : Fin m} (hij : i ≠ j) (K : X → X → ℝ≥0∞) :
    ∑ f : Fin m → X, mass p f * K (f i) (f j) =
      ∑ x, ∑ y, p x * p y * K x y := by
  classical
  have row (x : X) :
      ∑ f : Fin m → X, mass p f * (if f i = x then 1 else 0) * K x (f j) =
      ∑ y, p x * p y * K x y := by
    rw [two_coords p hp hij (fun z => if z = x then 1 else 0) (K x)]
    simp [mul_ite, mul_sum, mul_assoc]
  rw [← sum_congr rfl (fun x _ => row x), sum_comm (s := (univ : Finset X))]
  simp [mul_ite, ite_mul]

private lemma sample_bound (K : X → X → ℝ≥0∞) (c : ℝ≥0∞)
    (E : Finset (Fin m × Fin m)) (hne : E.Nonempty) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (h : ∀ f : Fin m → X, (E.card : ℝ≥0∞) * c ≤ ∑ e ∈ E, K (f e.1) (f e.2))
    (p : X → ℝ≥0∞) (hp : ∑ x, p x = 1) :
    c ≤ ∑ x, ∑ y, p x * p y * K x y := by
  have hcard : (E.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hne).ne'
  apply (ENNReal.mul_le_mul_iff_right hcard (ENNReal.natCast_ne_top _)).mp
  calc
    _ = ∑ f : Fin m → X, mass p f * (E.card * c) := by
      rw [← sum_mul, total_mass p hp, one_mul]
    _ ≤ ∑ f : Fin m → X, mass p f * ∑ e ∈ E, K (f e.1) (f e.2) :=
      sum_le_sum fun f _ => mul_le_mul_right (h f) _
    _ = ∑ _e ∈ E, ∑ x, ∑ y, p x * p y * K x y := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun e he => edge_mean p hp (hloop e he) K
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_opg_rendezvous_on_a_line_R1_H1_R1.H2 := by
  intro firstPass count c hc
  obtain ⟨n, m, E, hne, hloop, hcount⟩ := count c hc
  refine ⟨n, ?_⟩
  dsimp only
  intro p hp
  have bound := sample_bound (fun u v : Word n => (comparisons u v : ℝ≥0∞) / 4)
    c E hne hloop hcount p hp
  refine bound.trans (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_)
  have aux (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      (prefixes a b u v : ℝ≥0∞) ≤ hit a b u v :=
    (firstPass n u v a b ha hb).le.trans (min_le_right _ _)
  apply mul_le_mul_right
  apply ENNReal.div_le_div_right
  conv_lhs => simp only [comparisons, Nat.cast_add]
  exact add_le_add (add_le_add (add_le_add (aux 1 1 (.inl rfl) (.inl rfl))
    (aux 1 (-1) (.inl rfl) (.inr rfl))) (aux (-1) 1 (.inr rfl) (.inl rfl)))
    (aux (-1) (-1) (.inr rfl) (.inr rfl))

end
end OMA.R_opg_rendezvous_on_a_line_R1_H1_R1_H2_R1
