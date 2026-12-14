import OMAStatements.S_arxiv_2306_12713

namespace OMA.R_arxiv_2306_12713_R2

open OMA.S_arxiv_2306_12713

/-- Odd-order case of the Oberwolfach conjecture: decomposing K_v directly into copies of F. -/
def H1 : Prop :=
  ∀ (v : ℕ) (F : SimpleGraph (Fin v)), 3 ≤ v → v % 2 = 1 →
    (∀ x, (F.neighborSet x).ncard = 2) →
    cycleType F ∉ ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (⨆ i, H i) = ⊤

/-- Even-order case of the Oberwolfach conjecture: decomposing K_v minus a perfect matching into copies of F. -/
def H2 : Prop :=
  ∀ (v : ℕ) (F : SimpleGraph (Fin v)), 3 ≤ v → v % 2 = 0 →
    (∀ x, (F.neighborSet x).ncard = 2) →
    cycleType F ∉ ({{3, 3}, {4, 5}, {3, 3, 5}, {3, 3, 3, 3}} : Set (Multiset ℕ)) →
    ∃ (M : SimpleGraph (Fin v)) (k : ℕ) (H : Fin k → SimpleGraph (Fin v)),
      (∀ x, (M.neighborSet x).ncard = 1) ∧
      (∀ i, Nonempty (F ≃g H i)) ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧
      (∀ i, Disjoint (H i) M) ∧ (⨆ i, H i) ⊔ M = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2306_12713.main := by
  intro h1 h2 v F hv hreg hne
  by_cases hodd : v % 2 = 1
  · rcases h1 v F hv hodd hreg hne with ⟨k, H, hiso, hpw, hsup⟩
    refine ⟨⊥, k, H, fun _ => rfl, fun h0 => by omega, hiso, hpw,
      fun _ => disjoint_bot_right, ?_⟩
    simp [hsup]
  · have heven : v % 2 = 0 := by omega
    rcases h2 v F hv heven hreg hne with ⟨M, k, H, hM, hiso, hpw, hdisj, hsup⟩
    exact ⟨M, k, H, fun h1' => by omega, fun _ => hM, hiso, hpw, hdisj, hsup⟩

end OMA.R_arxiv_2306_12713_R2
