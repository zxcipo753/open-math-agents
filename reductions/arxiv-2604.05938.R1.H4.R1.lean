import OMAReductions.R_arxiv_2604_05938_R1

/-!
# Compactness in frequency for the global wave flow

A weight with finite sublevel sets can grow arbitrarily slowly. This
leaves the data at their given regularity. The weighted estimate gives
no decay in the cutoff indices. Stability is only needed one mode at a time.
-/

namespace OMA.R_arxiv_2604_05938_R1_H4_R1

open OMA.S_arxiv_2604_05938

/-- Global smooth flows with a uniform weighted bound on their differences. -/
def H1 : Prop :=
  ∀ β α s : ℝ, 1 / 4 < β → β < 1 / 3 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ),
      (∀ (N : ℕ) (t x : ℝ),
        z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
          let freq := |2 * Real.pi * (n : ℝ)| ^ β
          (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
            truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun x => z M t x - z K t x
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2)) →
      (Summable fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) →
      ∃ u : ℕ → ℝ → ℝ → ℝ, SolvesTruncations sample α β Set.univ u ∧
        ∀ R : ℝ, 0 < R → ∃ (w : ℤ → ℝ) (C : ℝ), 0 < C ∧
          (∀ L : ℝ, {n | w n < L}.Finite) ∧
          ∀ M K : ℕ, 0 < M → 0 < K → ∀ t ∈ Set.Icc (-R) R, ∀ F : Finset ℤ,
            F.sum (fun n => w n * (waveBracket n ^ (2 * s) *
                ‖spatialFourier (u M t) n - spatialFourier (u K t) n‖ ^ 2 +
              waveBracket n ^ (2 * (s - β)) *
                ‖spatialFourier (waveVelocity (u M) t) n -
                  spatialFourier (waveVelocity (u K) t) n‖ ^ 2)) ≤ C

/-- Stability at each fixed frequency, uniformly over bounded times. -/
def H2 : Prop :=
  ∀ β α s : ℝ, 1 / 4 < β → β < 1 / 3 → 1 / 2 < α → α < 1 - β → 0 < s → s < α - 1 / 2 →
    ∀ (sample : WaveNoise) (z : ℕ → ℝ → ℝ → ℝ),
      (∀ (N : ℕ) (t x : ℝ),
        z N t x = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).sum fun n =>
          let freq := |2 * Real.pi * (n : ℝ)| ^ β
          (truncatedData sample 0 α N n * (Real.cos (t * freq) : ℂ) +
            truncatedData sample 1 (α - β) N n * ((if n = 0 then t else Real.sin (t * freq) / freq : ℝ) : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I)).re) →
      (∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N,
        ∀ t ∈ Set.Icc (-R) R, ∀ x y : ℝ,
          let d : ℝ → ℝ := fun x => z M t x - z K t x
          |d x| ≤ ε ∧ |d x - d y| ≤ ε * |x - y| ^ ((s + α - 1 / 2) / 2)) →
      (Summable fun n : ℤ => waveBracket n ^ (2 * (s - α)) *
        (‖fourierNoise sample 0 n‖ ^ 2 + ‖fourierNoise sample 1 n‖ ^ 2)) →
      ∀ u : ℕ → ℝ → ℝ → ℝ, SolvesTruncations sample α β Set.univ u →
        ∀ R : ℝ, 0 < R → ∀ n : ℤ, ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N, ∀ t ∈ Set.Icc (-R) R,
            waveBracket n ^ (2 * s) *
                ‖spatialFourier (u M t) n - spatialFourier (u K t) n‖ ^ 2 +
              waveBracket n ^ (2 * (s - β)) *
                ‖spatialFourier (waveVelocity (u M) t) n -
                  spatialFourier (waveVelocity (u K) t) n‖ ^ 2 ≤ ε

theorem main : H1 → H2 → OMA.R_arxiv_2604_05938_R1.H4 := by
  classical
  intro tight modes β α s hb hb' ha ha' hs hs' sample z hz hfree hdata
  obtain ⟨u, hu, bound⟩ := tight β α s hb hb' ha ha' hs hs' sample z hz hfree hdata
  refine ⟨u, hu, ?_⟩
  intro R hR ε hε
  obtain ⟨w, C, hC, finite, weighted⟩ := bound R hR
  let E := fun (M K : ℕ) (t : ℝ) (n : ℤ) => waveBracket n ^ (2 * s) *
        ‖spatialFourier (u M t) n - spatialFourier (u K t) n‖ ^ 2 +
      waveBracket n ^ (2 * (s - β)) *
        ‖spatialFourier (waveVelocity (u M) t) n -
          spatialFourier (waveVelocity (u K) t) n‖ ^ 2
  have nn (M K : ℕ) (t : ℝ) (n : ℤ) : 0 ≤ E M K t n := by
    unfold E waveBracket
    positivity
  have low (S : Finset ℤ) (δ : ℝ) (hd : 0 < δ) :
      ∃ N : ℕ, ∀ M ≥ N, ∀ K ≥ N, ∀ t ∈ Set.Icc (-R) R, S.sum (E M K t) ≤ δ := by
    induction S using Finset.induction_on generalizing δ with
    | empty => exact ⟨0, fun _ _ _ _ _ _ => by simpa using hd.le⟩
    | @insert n S hn ih =>
      obtain ⟨A, hA⟩ := ih (δ / 2) (half_pos hd)
      obtain ⟨B, hB⟩ := modes β α s hb hb' ha ha' hs hs' sample z hz hfree hdata
        u hu R hR n (δ / 2) (half_pos hd)
      refine ⟨max A B, ?_⟩
      intro M hM K hK t ht
      rw [Finset.sum_insert hn, ← add_halves δ]
      exact add_le_add (hB M (le_max_right _ _ |>.trans hM) K (le_max_right _ _ |>.trans hK) t ht)
        (hA M (le_max_left _ _ |>.trans hM) K (le_max_left _ _ |>.trans hK) t ht)
  let L := C / (ε / 2)
  have hL : 0 < L := by unfold L; positivity
  let S := (finite L).toFinset
  obtain ⟨N, hN⟩ := low S (ε / 2) (half_pos hε)
  refine ⟨N + 1, ?_⟩
  intro M hM K hK t ht F
  change F.sum (E M K t) ≤ ε
  have high : (F \ S).sum (E M K t) ≤ ε / 2 := by
    apply le_of_mul_le_mul_left _ hL
    rw [show L * (ε / 2) = C from div_mul_cancel₀ C (half_pos hε).ne', Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) (weighted M K (by omega) (by omega) t ht (F \ S))
    intro n hn
    have out := (Finset.mem_sdiff.mp hn).2
    have hw : L ≤ w n := le_of_not_gt fun h => out ((finite L).mem_toFinset.mpr h)
    exact mul_le_mul_of_nonneg_right hw (nn M K t n)
  have small : (F ∩ S).sum (E M K t) ≤ ε / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun n _ _ => nn M K t n)).trans (hN M (by omega) K (by omega) t ht)
  have disj : Disjoint (F \ S) (F ∩ S) := by
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have cover : (F \ S) ∪ (F ∩ S) = F := by
    ext n
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have total := add_le_add high small
  rw [← Finset.sum_union disj, cover, add_halves] at total
  exact total

end OMA.R_arxiv_2604_05938_R1_H4_R1
