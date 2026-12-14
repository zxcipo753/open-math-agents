import OMAStatements.S_arxiv_2001_06995

/-!
# Reduction for arXiv:2001.06995 (Strong Novák Conjecture)

We unconditionally discharge `v = 1` (since `ZMod 1` has cardinality `1 < 3`, no subset has
cardinality `3`, forcing `blocks = ∅` and `reps = ∅`). The remaining orders `v ≥ 7` with
`v % 6 = 1` are split modulo `12`:
* `H1`: `v % 12 = 1`,
* `H2`: `v % 12 = 7`.
-/

namespace OMA.R_arxiv_2001_06995_R2

private lemma case_one (blocks : Finset (Finset (ZMod 1)))
    (hsts : OMA.S_arxiv_2001_06995.IsCyclicSteinerTripleSystem blocks) :
    ∃ reps : Finset (Finset (ZMod 1)), OMA.S_arxiv_2001_06995.IsSymmetricRepresentativeFamily blocks reps := by
  have hempty : blocks = ∅ := by
    ext B
    simp only [Finset.notMem_empty, iff_false]
    intro hB
    have hcard : B.card = 3 := hsts.1 B hB
    have hle : B.card ≤ Fintype.card (ZMod 1) := Finset.card_le_univ B
    simp only [ZMod.card] at hle
    omega
  subst hempty
  refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩ <;> simp

def H1 : Prop :=
  ∀ v : ℕ, 7 ≤ v → v % 12 = 1 → ∀ blocks : Finset (Finset (ZMod v)),
    OMA.S_arxiv_2001_06995.IsCyclicSteinerTripleSystem blocks →
    ∃ reps : Finset (Finset (ZMod v)), OMA.S_arxiv_2001_06995.IsSymmetricRepresentativeFamily blocks reps

def H2 : Prop :=
  ∀ v : ℕ, 7 ≤ v → v % 12 = 7 → ∀ blocks : Finset (Finset (ZMod v)),
    OMA.S_arxiv_2001_06995.IsCyclicSteinerTripleSystem blocks →
    ∃ reps : Finset (Finset (ZMod v)), OMA.S_arxiv_2001_06995.IsSymmetricRepresentativeFamily blocks reps

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_06995.main := by
  intro h1 h2 v hv blocks hsts
  by_cases hv1 : v = 1
  · subst hv1
    exact case_one blocks hsts
  · have hv7 : 7 ≤ v := by omega
    have hmod12 : v % 12 = 1 ∨ v % 12 = 7 := by omega
    rcases hmod12 with h1m | h7m
    · exact h1 v hv7 h1m blocks hsts
    · exact h2 v hv7 h7m blocks hsts

end OMA.R_arxiv_2001_06995_R2
