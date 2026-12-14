import OMAStatements.S_arxiv_2512_24832

namespace OMA.R_arxiv_2512_24832_R2

open OMA.S_arxiv_2512_24832

/-- Finite-n contact maximality of the order-7 hyperbolic disk diameter. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ d : ℝ, 0 < d →
    maxContacts d n ≤ maxContacts orderSevenDiameter n

/-- Strict asymptotic contact-density maximality of the order-7 hyperbolic disk diameter. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → d ≠ orderSevenDiameter →
    contactDensity d < contactDensity orderSevenDiameter

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2512_24832.main := fun h1 h2 =>
  ⟨h1, h2⟩

end OMA.R_arxiv_2512_24832_R2
