import OMAReductions.R_CernyConjecture_cerny_conjecture_R2

/-!
# Exact Discharge of `|σ| ≤ 2` and Permutation-Letter vs. Defect-Everywhere Split for the Černý Conjecture (`R2.H2`)

Unconditionally proves the Černý bound `w.length ≤ (|σ| - 1)^2` for all synchronizing automata with
at most `2` states (`Fintype.card σ ≤ 2`):
- for `|σ| ≤ 1`, the empty word `[]` synchronizes in length `0 ≤ (|σ| - 1)^2`;
- for `|σ| = 2`, if every letter acted injectively on `σ`, then every word would act injectively,
  contradicting synchronization on two distinct states; hence some letter `a : α` collapses the
  two states to a single image, and `[a]` synchronizes in length `1 = (2 - 1)^2`.

Then splits the remaining non-Eulerian synchronizing automata (`3 ≤ Fintype.card σ`) into:
- `H1`: automata admitting at least one bijective (permutation) letter (`∃ a, Function.Bijective (fun s => M.step s a)`);
- `H2`: automata in which every letter is non-bijective (`∀ a, ¬ Function.Bijective (fun s => M.step s a)`).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R3

private lemma evalFrom_injective_of_step_injective {α σ : Type} (M : DFA α σ)
    (hinj : ∀ a : α, Function.Injective (fun s : σ => M.step s a)) :
    ∀ w : List α, Function.Injective (fun s : σ => M.evalFrom s w) := by
  intro w
  induction w with
  | nil =>
    intro x y hxy
    simpa using hxy
  | cons a t ih =>
    intro x y hxy
    simp only [DFA.evalFrom_cons] at hxy
    exact hinj a (ih hxy)

private lemma card_le_two_case {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (hsync : M.IsSynchronizing) (hle : Fintype.card σ ≤ 2) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  obtain ⟨r, q₀, hreset⟩ := hsync
  by_cases h1 : Fintype.card σ ≤ 1
  · have : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp h1
    refine ⟨[], ⟨q₀, fun x => Subsingleton.elim _ _⟩, by simp⟩
  · have h2 : Fintype.card σ = 2 := by omega
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card σ)
    have hnot_all_inj : ¬ ∀ a : α, Function.Injective (fun s : σ => M.step s a) := by
      intro hall
      have hrinj := evalFrom_injective_of_step_injective M hall r
      have heq : M.evalFrom x r = M.evalFrom y r := (hreset x).trans (hreset y).symm
      exact hxy (hrinj heq)
    push Not at hnot_all_inj
    obtain ⟨a, ha⟩ := hnot_all_inj
    unfold Function.Injective at ha
    push Not at ha
    obtain ⟨u, v, huv_eq, huv_ne⟩ := ha
    have hcover : ∀ s : σ, s = u ∨ s = v := by
      classical
      intro s
      have hcard_pair : ({u, v} : Finset σ).card = 2 := Finset.card_pair huv_ne
      have huniv : ({u, v} : Finset σ) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard_pair, h2])
      have hs : s ∈ ({u, v} : Finset σ) := by rw [huniv]; exact Finset.mem_univ s
      simpa using hs
    refine ⟨[a], ⟨M.step u a, fun s => ?_⟩, ?_⟩
    · simp only [DFA.evalFrom_singleton]
      rcases hcover s with rfl | rfl
      · rfl
      · exact huv_eq.symm
    · rw [h2]; norm_num

/-- Non-Eulerian synchronizing automata with `3 ≤ |σ|` having at least one bijective (permutation) letter. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    3 ≤ Fintype.card σ →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∃ a : α, Function.Bijective (fun s : σ => M.step s a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

/-- Non-Eulerian synchronizing automata with `3 ≤ |σ|` in which every letter is non-bijective. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    3 ≤ Fintype.card σ →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    (∀ a : α, ¬ Function.Bijective (fun s : σ => M.step s a)) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2

theorem main :
    H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2.H2 := by
  intro h1 h2 α σ _ _ M hsync hneul
  by_cases hle : Fintype.card σ ≤ 2
  · exact card_le_two_case M hsync hle
  · have h3 : 3 ≤ Fintype.card σ := by omega
    by_cases hbij : ∃ a : α, Function.Bijective (fun s : σ => M.step s a)
    · exact h1 M hsync h3 hneul hbij
    · push Not at hbij
      exact h2 M hsync h3 hneul hbij

end OMA.R_CernyConjecture_cerny_conjecture_R2_H2_R3
