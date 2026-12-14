import FormalConjectures.ErdosProblems.«695»

/-!
# Reduction for Erdős Problem 695

We unconditionally prove that every prime chain `q` with `q (i + 1) % q i = 1` satisfies
`q 0 = 2 ∨ (3 ≤ q 0 ∧ Odd (q 0))`, and split the conjecture on the initial prime `q 0`:
* `H1`: chains starting at `q 0 = 2`,
* `H2`: chains starting at an odd prime `q 0 ≥ 3` (where every step satisfies `2 * q i + 1 ≤ q (i + 1)`).
-/

namespace OMA.R_Erdos695_erdos_695_R3

open Filter

private lemma step_ge_two_mul_add_one {q : ℕ → ℕ}
    (hmono : StrictMono q) (hprime : ∀ i, (q i).Prime) (hmod : ∀ i, q (i + 1) % q i = 1)
    (hodd0 : 3 ≤ q 0) (i : ℕ) : 2 * q i + 1 ≤ q (i + 1) := by
  have hlt : q i < q (i + 1) := hmono (Nat.lt_succ_self i)
  have hge3_i : 3 ≤ q i := le_trans hodd0 (hmono.monotone (Nat.zero_le i))
  have hge3_next : 3 ≤ q (i + 1) := by omega
  have hodd_i : q i % 2 = 1 := by
    rcases (hprime i).eq_two_or_odd with h2 | h1
    · omega
    · exact h1
  have hodd_next : q (i + 1) % 2 = 1 := by
    rcases (hprime (i + 1)).eq_two_or_odd with h2 | h1
    · omega
    · exact h1
  have hm := hmod i
  have hdiv : q (i + 1) = q i * (q (i + 1) / q i) + 1 := by
    have := Nat.div_add_mod (q (i + 1)) (q i)
    omega
  have hq_ge2 : 2 ≤ q (i + 1) / q i := by
    by_contra hlt2
    have hle1 : q (i + 1) / q i ≤ 1 := by omega
    interval_cases h : q (i + 1) / q i <;> simp only [mul_zero, mul_one] at hdiv <;> omega
  nlinarith

def H1 : Prop :=
  ∀ {q : ℕ → ℕ}, StrictMono q → (∀ i, (q i).Prime) → (∀ i, q (i + 1) % q i = 1) →
    q 0 = 2 → Tendsto (fun k => (q k : ℝ) ^ (1 / k : ℝ)) atTop atTop

def H2 : Prop :=
  ∀ {q : ℕ → ℕ}, StrictMono q → (∀ i, (q i).Prime) → (∀ i, q (i + 1) % q i = 1) →
    3 ≤ q 0 → (∀ i, 2 * q i + 1 ≤ q (i + 1)) →
    Tendsto (fun k => (q k : ℝ) ^ (1 / k : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos695.erdos_695 := by
  intro h1 h2 q hmono hprime hmod
  by_cases h2_0 : q 0 = 2
  · exact h1 hmono hprime hmod h2_0
  · have h3 : 3 ≤ q 0 := by
      have := (hprime 0).two_le
      omega
    exact h2 hmono hprime hmod h3 (step_ge_two_mul_add_one hmono hprime hmod h3)

end OMA.R_Erdos695_erdos_695_R3
