import FormalConjectures.GreensOpenProblems.«44»

/-!
# Large-Sieve (`p_{999}^2 < N`) vs. Large-Prime (`N ≤ p_{999}^2`) Split for Green 44 (`R2`)

Splits `Green44.green_44` at the large-sieve threshold `p_{999} < N^{1/2}`:
- `H1`: Large-sieve regime `(p 999) ^ 2 < N` (where the bound holds by the large sieve).
- `H2`: Open large-prime regime `N ≤ (p 999) ^ 2` with `(p 999) ^ 10 < N ^ 9`.
-/

namespace OMA.R_Green44_green_44_R2

/-- Large-sieve regime `(p 999) ^ 2 < N` of Green's Problem 44. -/
def H1 : Prop :=
  ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
    (∀ i, (p i).Prime) →
    StrictMono p →
    (p 999) ^ 2 < N →
    (∀ i, (A i).card = (p i) / 2) →
    10 * ((Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)).card ≤ N

/-- Open large-prime regime `N ≤ (p 999) ^ 2` and `(p 999) ^ 10 < N ^ 9` of Green's Problem 44. -/
def H2 : Prop :=
  ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
    (∀ i, (p i).Prime) →
    StrictMono p →
    N ≤ (p 999) ^ 2 →
    (p 999) ^ 10 < N ^ 9 →
    (∀ i, (A i).card = (p i) / 2) →
    10 * ((Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)).card ≤ N

theorem main : H1 → H2 → type_of% @Green44.green_44 := by
  intro h1 h2 N p A
  dsimp only
  intro hprime hmono hlt hcard
  by_cases hls : (p 999) ^ 2 < N
  · exact h1 N p A hprime hmono hls hcard
  · exact h2 N p A hprime hmono (le_of_not_gt hls) hlt hcard

end OMA.R_Green44_green_44_R2
