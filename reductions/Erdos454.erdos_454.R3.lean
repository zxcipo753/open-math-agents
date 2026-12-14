import FormalConjectures.ErdosProblems.«454»

/-!
# Reduction for Erdős Problem 454

We unconditionally prove that `limsup g atTop = ⊤` in `ℕ∞` follows from frequent lower bounds
`∀ M : ℕ, ∃ᶠ n in atTop, (M : ℕ∞) ≤ g n`. We decompose the problem at Pomerance's bound:
* `H1`: `2 ≤ limsup g atTop` (Pomerance's theorem),
* `H2`: upgrading `2 ≤ limsup g atTop` to arbitrarily large frequent values `(M : ℕ∞) ≤ g n`.
-/

namespace OMA.R_Erdos454_erdos_454_R3

open Filter

private lemma limsup_eq_top_of_frequently {g : ℕ → ℕ∞}
    (h : ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, (M : ℕ∞) ≤ g n) :
    limsup g atTop = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, limsup g atTop = (m : ℕ∞) := by
    cases hval : limsup g atTop with
    | top => exact False.elim (hne hval)
    | coe m => exact ⟨m, rfl⟩
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ limsup g atTop :=
    Filter.le_limsup_of_frequently_le (h (m + 1))
  rw [hm] at hle
  have hnat : m + 1 ≤ m := ENat.natCast_le_natCast.mp hle
  omega

def H1 : Prop :=
  2 ≤ limsup (fun n => (Erdos454.f n - 2 * n.nth Prime : ℕ∞)) atTop

def H2 : Prop :=
  (2 ≤ limsup (fun n => (Erdos454.f n - 2 * n.nth Prime : ℕ∞)) atTop) → ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, (M : ℕ∞) ≤ (Erdos454.f n - 2 * n.nth Prime : ℕ∞)

theorem main : H1 → H2 → type_of% @Erdos454.erdos_454 := by
  intro h1 h2
  exact limsup_eq_top_of_frequently (h2 h1)

end OMA.R_Erdos454_erdos_454_R3
