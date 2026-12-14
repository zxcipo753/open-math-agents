import OMAStatements.S_arxiv_2410_10147

namespace OMA.R_arxiv_2410_10147_R2

open OMA.S_arxiv_2410_10147

def H1 : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → 0 ≤ ρ → ρ ≤ 1 →
    ∀ f : Cube n → Bool, Balanced f →
      ∀ (k : Fin n) (s : Bool), stab ρ f ≤ stab ρ (fun x => x k == s)

def H2 : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → 0 ≤ ρ → ρ ≤ 1 →
    ∀ f : Cube n → Bool, Balanced f →
      ∀ (k : Fin n) (s : Bool), stabSym ρ f ≤ stabSym ρ (fun x => x k == s)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_10147.main := by
  intro h1 h2 n ρ hn h0 h1ρ f hbal k s
  exact ⟨h1 n ρ hn h0 h1ρ f hbal k s, h2 n ρ hn h0 h1ρ f hbal k s⟩

end OMA.R_arxiv_2410_10147_R2
