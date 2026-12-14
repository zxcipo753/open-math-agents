import OMAReductions.R_arxiv_2401_10853_R1

/-!
# Pruning and packing for a connected forbidden graph

Pruning gives an induced graph of order m with large minimum degree.
The forcing threshold there involves the extremal number at m, whereas
the desired estimate uses order n. Pack whole blocks of size m and
absorb the leftover vertices at a cost of at most a factor of two.
-/

namespace OMA.R_arxiv_2401_10853_R1_H2_R1

open SimpleGraph
open scoped Classical

/-- Disjoint unions preserve avoidance of a connected graph. -/
def H1 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), 3 ≤ h → H.Connected → ∀ a b : ℕ,
    extremalNumber a H + extremalNumber b H ≤ extremalNumber (a + b) H

/-- Delete low-degree vertices until all remaining degrees meet the original
edge-to-vertex ratio. The embedding must preserve nonedges as well. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < G.edgeSet.ncard →
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)), 0 < m ∧ m ≤ n ∧
      Nonempty (F ↪g G) ∧ G.edgeSet.ncard ≤ n * F.minDegree

/-- A minimum-degree threshold forcing an induced copy. -/
def H3 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)), 3 ≤ h → H.Connected → ¬ H.IsTree → H.Colorable 2 →
    (¬ ∃ v : Fin h, ∀ u w : Fin h, H.Adj u w → u = v ∨ w = v) →
    ∀ s : ℕ, 2 ≤ s → (completeBipartiteGraph (Fin s) (Fin s)).Free H →
      ∃ C : ℕ, 0 < C ∧ ∀ (m : ℕ) (F : SimpleGraph (Fin m)),
        (completeBipartiteGraph (Fin s) (Fin s)).Free F →
        C * extremalNumber m H < m * F.minDegree → Nonempty (H ↪g F)

lemma pack (e : ℕ → ℕ) (add : ∀ a b, e a + e b ≤ e (a + b))
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    n * e m ≤ 2 * m * e n := by
  have blocks (k r : ℕ) (h : m * k ≤ r) : k * e m ≤ e r := by
    induction k generalizing r with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ] at h
      rw [Nat.succ_mul]
      calc
        _ ≤ e (r - m) + e m := Nat.add_le_add_right (ih (r - m) (by omega)) _
        _ ≤ e (r - m + m) := add _ _
        _ = e r := by rw [Nat.sub_add_cancel (by omega)]
  have hk := Nat.div_pos hmn hm
  calc
    n * e m ≤ (m * (n / m + 1)) * e m :=
      Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n hm).le
    _ ≤ (m * (2 * (n / m))) * e m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * m * (n / m * e m) := by ring
    _ ≤ 2 * m * e n := Nat.mul_le_mul_left _ (blocks _ _ (Nat.mul_div_le n m))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2401_10853_R1.H2 := by
  intro add prune force h H hh conn tree col star s hs freeH
  obtain ⟨C, hC, hforce⟩ := force h H hh conn tree col star s hs freeH
  refine ⟨↑(2 * C), by positivity, ?_⟩
  intro n G freeG avoid
  suffices bound : G.edgeSet.ncard ≤ 2 * C * extremalNumber n H by
    exact_mod_cast bound
  by_cases hg : 0 < G.edgeSet.ncard
  · obtain ⟨m, F, hm, hmn, ⟨i⟩, hd⟩ := prune n G hg
    have freeF : (completeBipartiteGraph (Fin s) (Fin s)).Free F := by
      rintro ⟨j⟩
      exact freeG ⟨i.toCopy.comp j⟩
    have low : m * F.minDegree ≤ C * extremalNumber m H := by
      by_contra! high
      obtain ⟨j⟩ := hforce m F freeF high
      exact avoid ⟨i.comp j⟩
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m * G.edgeSet.ncard ≤ m * (n * F.minDegree) := Nat.mul_le_mul_left _ hd
      _ = n * (m * F.minDegree) := by ring
      _ ≤ n * (C * extremalNumber m H) := Nat.mul_le_mul_left _ low
      _ = C * (n * extremalNumber m H) := by ring
      _ ≤ C * (2 * m * extremalNumber n H) :=
        Nat.mul_le_mul_left _ (pack (fun r => extremalNumber r H) (add h H hh conn) m n hm hmn)
      _ = m * (2 * C * extremalNumber n H) := by ring
  · omega

end OMA.R_arxiv_2401_10853_R1_H2_R1
