import OMAStatements.S_erdos_1103

/-!
# Reduction for Erdős Problem 1103

We unconditionally prove three structural constraints on any infinite set `A ⊆ ℕ`
with `Squarefree (a + b)` for all `a, b ∈ A`:
1. Every `a ∈ A` is odd (if `2 ∣ a`, then `2 * 2 ∣ a + a`, contradicting `Squarefree (a + a)`).
2. All elements of `A` are congruent modulo `4` (if `a % 4 = 1` and `b % 4 = 3`, then
   `2 * 2 ∣ a + b`, contradicting `Squarefree (a + b)`).
3. The constant-growth case `C = 0` is impossible by strict monotonicity of `Nat.nth (· ∈ A)`.

Thus the problem reduces to polynomial bounds `C ≥ 1` on two mutually exclusive residue classes:
* `H1`: `∀ a ∈ A, a % 4 = 1`,
* `H2`: `∀ a ∈ A, a % 4 = 3`.
-/

namespace OMA.R_erdos_1103_R1

open Filter

private lemma mem_odd {A : Set ℕ} (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b))
    {a : ℕ} (ha : a ∈ A) : a % 2 = 1 := by
  by_contra hne
  have hmod : a % 2 = 0 := by omega
  have hdvd : 2 * 2 ∣ a + a := ⟨a / 2, by omega⟩
  have hunit := hsq a ha a ha 2 hdvd
  have : 2 = 1 := Nat.isUnit_iff.mp hunit
  omega

private lemma all_mod_four_eq {A : Set ℕ} (hinf : A.Infinite)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) :
    (∀ a ∈ A, a % 4 = 1) ∨ (∀ a ∈ A, a % 4 = 3) := by
  obtain ⟨a0, ha0⟩ := hinf.nonempty
  have hodd0 := mem_odd hsq ha0
  have hcases0 : a0 % 4 = 1 ∨ a0 % 4 = 3 := by omega
  rcases hcases0 with h1 | h3
  · left
    intro b hb
    have hoddb := mem_odd hsq hb
    by_contra hne
    have hb3 : b % 4 = 3 := by omega
    have hdvd : 2 * 2 ∣ a0 + b := ⟨(a0 + b) / 4, by omega⟩
    have hunit := hsq a0 ha0 b hb 2 hdvd
    have : 2 = 1 := Nat.isUnit_iff.mp hunit
    omega
  · right
    intro b hb
    have hoddb := mem_odd hsq hb
    by_contra hne
    have hb1 : b % 4 = 1 := by omega
    have hdvd : 2 * 2 ∣ a0 + b := ⟨(a0 + b) / 4, by omega⟩
    have hunit := hsq a0 ha0 b hb 2 hdvd
    have : 2 = 1 := Nat.isUnit_iff.mp hunit
    omega

private lemma no_zero_exp {A : Set ℕ} (hinf : A.Infinite) :
    ¬ ∀ᶠ j : ℕ in atTop, Nat.nth (· ∈ A) j ≤ j ^ 0 := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hmono : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono hinf
  have hle : max N 2 ≤ Nat.nth (· ∈ A) (max N 2) := hmono.id_le (max N 2)
  have hub : Nat.nth (· ∈ A) (max N 2) ≤ (max N 2) ^ 0 := hN (max N 2) (le_max_left N 2)
  simp only [pow_zero] at hub
  omega

def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, a % 4 = 1) →
    (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
    ¬ ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j : ℕ in atTop, Nat.nth (· ∈ A) j ≤ j ^ C

def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, a % 4 = 3) →
    (∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) →
    ¬ ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j : ℕ in atTop, Nat.nth (· ∈ A) j ≤ j ^ C

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1103.main := by
  intro h1 h2 A hinf hsq ⟨C, hC⟩
  by_cases hC0 : C = 0
  · subst hC0
    exact no_zero_exp hinf hC
  · have hC1 : 1 ≤ C := by omega
    rcases all_mod_four_eq hinf hsq with hmod1 | hmod3
    · exact h1 A hinf hmod1 hsq ⟨C, hC1, hC⟩
    · exact h2 A hinf hmod3 hsq ⟨C, hC1, hC⟩

end OMA.R_erdos_1103_R1
