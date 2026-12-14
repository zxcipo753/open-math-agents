import OMAStatements.S_arxiv_2507_05732

namespace OMA.R_arxiv_2507_05732_R2

open OMA.S_arxiv_2507_05732

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ),
    1 ≤ d → d % 2 = 0 → 1 ≤ m → m ≤ r → r ≤ Nat.choose (d + m) m →
    ∃ a : Exponents d m,
      allowed a ∧ rank a = r - (m - 1) ∧
      (∃ forms : Fin r → Form K m, system d forms ∧
        (finiteLocus forms).ncard = predicted a) ∧
      (∀ forms : Fin r → Form K m, system d forms →
        (finiteLocus forms).ncard ≤ predicted a)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (d m r : ℕ),
    1 ≤ d → d % 2 = 1 → 1 ≤ m → m ≤ r → r ≤ Nat.choose (d + m) m →
    ∃ a : Exponents d m,
      allowed a ∧ rank a = r - (m - 1) ∧
      (∃ forms : Fin r → Form K m, system d forms ∧
        (finiteLocus forms).ncard = predicted a) ∧
      (∀ forms : Fin r → Form K m, system d forms →
        (finiteLocus forms).ncard ≤ predicted a)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_05732.main := by
  intro hev hodd K _ _ d m r hd hm hmr hr
  by_cases hp : d % 2 = 0
  · exact hev K d m r hd hp hm hmr hr
  · exact hodd K d m r hd (by omega) hm hmr hr

end OMA.R_arxiv_2507_05732_R2
