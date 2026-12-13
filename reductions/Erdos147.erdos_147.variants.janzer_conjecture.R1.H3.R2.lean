import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R1

/-!
# Split of Janzer's Regular-Subgraph Conjecture (`Erdos147.R1.H3`, odd `5 ≤ r`) into `r = 5` vs Odd `7 ≤ r`

Separates odd regularity degrees `5 ≤ r` in `Erdos147.erdos_147.variants.janzer_conjecture.R1.H3`
into the base odd degree `r = 5` (`ε ≤ 1 / 15`) and higher odd degrees `7 ≤ r`.
-/

open Filter Asymptotics SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R2

/-- `5`-regular bipartite subgraph threshold (`r = 5`, `0 < ε ≤ 1 / 15`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (1 : ℝ) / 15 →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (C : ℝ), 0 < q ∧ H.IsRegularOfDegree 5 ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsBipartite →
        (∀ v, C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 5 + ε) < G.degree v) → H ⊑ G

/-- Higher odd regular bipartite subgraph threshold (`7 ≤ r`, `Odd r`). -/
def H2 : Prop :=
  ∀ (r : ℕ), 7 ≤ r → Odd r → ∀ ε : ℝ, 0 < ε →
    ε ≤ 2 / ((r : ℝ) * ((r : ℝ) + 1)) →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (C : ℝ), 0 < q ∧ H.IsRegularOfDegree r ∧ 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsBipartite →
        (∀ v, C * (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + ε) < G.degree v) → H ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1.H3 := by
  intro h1 h2 r hr hodd ε hε hle
  by_cases hr5 : r = 5
  · subst hr5
    have hle' : ε ≤ (1 : ℝ) / 15 := by norm_num at hle; exact hle
    have hres := h1 ε hε hle'
    have hexp : (1 : ℝ) - 2 / ((5 : ℕ) : ℝ) + ε = (3 : ℝ) / 5 + ε := by norm_num
    simpa only [hexp] using hres
  · obtain ⟨k, hk⟩ := hodd
    exact h2 r (by omega) ⟨k, hk⟩ ε hε hle

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R2
