import OMAStatements.S_arxiv_2403_18075

/-!
# Span-Surjectivity & Two-Way Kernel Comparison Reduction for `arxiv-2403.18075`

Decomposes Zhao's finite and symmetric Euler sum conjecture (Kaneko–Zagier isomorphism for
alternating Euler sums of weight `w ≥ 1`) into its three distinct components:
- `H1`: surjectivity onto ordinary Euler sums modulo lower-weight `π² / 6` products
  (`ordinarySpan w 1 = symmetricSpan w ⊔ products`),
- `H2`: forward kernel comparison — eventual mod-`p` vanishing of finite Euler sums implies
  the corresponding symmetric Euler sum lies in `products`,
- `H3`: reverse kernel comparison — symmetric Euler sums lying in `products` vanish modulo
  all sufficiently large primes `p`.
-/

open Filter OMA.S_arxiv_2403_18075

namespace OMA.R_arxiv_2403_18075_R1

/-- Surjectivity: weight-`w` ordinary Euler sums are spanned by symmetric Euler sums together
with `(π² / 6)` times weight-`(w - 2)` ordinary Euler sums. -/
def H1 : Prop :=
  ∀ w : ℕ, 0 < w →
    ordinarySpan w 1 = symmetricSpan w ⊔ ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6)

/-- Forward kernel inclusion: any weight-`w` integer combination of finite Euler sums vanishing
modulo all sufficiently large primes gives a symmetric Euler sum in `products`. -/
def H2 : Prop :=
  ∀ w : ℕ, 0 < w → ∀ c : EulerWord →₀ ℤ, (∀ s ∈ c.support, weight s = w) →
    (∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, reduceCombination p hp c = 0) →
    (c.sum fun s a => (a : ℝ) * symmetric s) ∈ ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6)

/-- Reverse kernel inclusion: any weight-`w` integer combination whose symmetric Euler sum lies
in `products` vanishes modulo all sufficiently large primes `p`. -/
def H3 : Prop :=
  ∀ w : ℕ, 0 < w → ∀ c : EulerWord →₀ ℤ, (∀ s ∈ c.support, weight s = w) →
    (c.sum fun s a => (a : ℝ) * symmetric s) ∈ ordinarySpan ((w : ℤ) - 2) (Real.pi ^ 2 / 6) →
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, reduceCombination p hp c = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2403_18075.main := by
  intro h1 h2 h3 w hw
  exact ⟨h1 w hw, fun c hc => ⟨h2 w hw c hc, h3 w hw c hc⟩⟩

end OMA.R_arxiv_2403_18075_R1
