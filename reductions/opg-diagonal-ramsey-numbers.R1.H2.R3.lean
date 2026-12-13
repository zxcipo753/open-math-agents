import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

/-!
# Comparing dyadic upper growth with triadic lower growth

Write u(n) = log R(n,n) / n. Each hypothesis concerns just one dilation
and allows a vanishing correction of arbitrary rate. The corrections
need not agree. Iteration compares two unrelated starting values because
the ratios of powers of two to powers of three meet every open interval
in the positive half-line. Only the unnormalized logarithm needs to be
monotone between the two orbits.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R3

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

/-- Take two close remainders after division by log 3. Unique prime
divisors ensure that the small step obtained this way is nonzero. -/
private theorem small_step (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℕ, let d := (a : ℝ) * Real.log 2 - b * Real.log 3
               d ≠ 0 ∧ |d| < ε := by
  have hx : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let q (n : ℕ) := ⌊(n : ℝ) * Real.log 2 / Real.log 3⌋₊
  let r (n : ℕ) := (n : ℝ) * Real.log 2 - q n * Real.log 3
  have hr (n : ℕ) : r n ∈ Set.Icc 0 (Real.log 3) := by
    have h₁ : (q n : ℝ) * Real.log 3 ≤ n * Real.log 2 :=
      (le_div_iff₀ hy).mp (Nat.floor_le (by positivity))
    have h₂ := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one ((n : ℝ) * Real.log 2 / Real.log 3))
    change (n : ℝ) * Real.log 2 < ((q n : ℝ) + 1) * Real.log 3 at h₂
    exact ⟨sub_nonneg.mpr h₁, by unfold r; linarith⟩
  obtain ⟨_, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  have h := hN (N+1) (by omega) N le_rfl
  rw [Real.dist_eq, Function.comp_apply, Function.comp_apply] at h
  have hp : φ N < φ (N+1) := hφ (Nat.lt_succ_self _)
  have hq : q (φ N) ≤ q (φ (N+1)) :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.le) hx.le) hy.le)
  let a := φ (N+1) - φ N
  let b := q (φ (N+1)) - q (φ N)
  refine ⟨a, b, ?_, ?_⟩
  · intro he
    have heq : (2 : ℝ)^a = (3 : ℝ)^b := by
      apply Real.log_injOn_pos (by show (0 : ℝ) < 2^a; positivity)
        (by show (0 : ℝ) < 3^b; positivity)
      rw [Real.log_pow, Real.log_pow]
      exact sub_eq_zero.mp he
    have hn : (2 : ℕ)^a = 3^b := by exact_mod_cast heq
    have hc := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
    exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (n := a)
      (Nat.sub_pos_of_lt hp).ne').ne' (hc.eq_one_of_dvd (dvd_of_eq hn))
  · dsimp [a, b]
    rw [Nat.cast_sub hp.le, Nat.cast_sub hq]
    unfold r at h
    convert h using 2
    ring

/-- Translate the target interval by a large multiple of y, then
move across it in positive steps smaller than its length. -/
private theorem hit (x y l u : ℝ) (hy : 0 < y) (a b : ℕ)
    (hp : 0 < a*x - b*y) (hs : a*x - b*y < u-l) :
    ∃ i j : ℕ, l < i*x - j*y ∧ i*x - j*y < u := by
  let d := a*x - b*y
  obtain ⟨k, hk⟩ := exists_nat_gt (-l / y)
  have hl : 0 ≤ l + k*y := by linarith [(div_lt_iff₀ hy).mp hk]
  let n := ⌊(l + k*y) / d⌋₊
  have hlow : l + k*y < ((n : ℝ) + 1)*d :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hhigh : (n : ℝ)*d ≤ l + k*y :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hl hp.le))
  refine ⟨(n+1)*a, (n+1)*b+k, ?_⟩
  push_cast
  dsimp [d] at hlow hhigh
  constructor <;> linarith

private theorem log_dense (l u : ℝ) (h : l < u) :
    ∃ a b : ℕ, l < a*Real.log 2 - b*Real.log 3 ∧ a*Real.log 2 - b*Real.log 3 < u := by
  obtain ⟨a, b, hn, hs⟩ := small_step (u-l) (sub_pos.mpr h)
  rcases lt_or_gt_of_ne hn with hn | hn
  · obtain ⟨j, i, h₁, h₂⟩ := hit (Real.log 3) (Real.log 2) (-u) (-l)
      (Real.log_pos (by norm_num)) b a (by linarith) (by linarith [(abs_lt.mp hs).1])
    exact ⟨i, j, by linarith, by linarith⟩
  · exact hit _ _ _ _ (Real.log_pos (by norm_num)) a b hn (lt_of_le_of_lt (le_abs_self _) hs)

/-- An upper bound on the dyadic orbit of j dominates a lower bound
on the triadic orbit of k. There is no uniform growth bound assumed. -/
private theorem compare_orbits (F : ℕ → ℝ) (hF : ∀ m n : ℕ, 0 < m → m ≤ n → F m ≤ F n)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (x y : ℝ) (hx : 0 < x)
    (hu : ∀ a : ℕ, F (2^a*j) / ((2^a*j : ℕ) : ℝ) ≤ x)
    (hl : ∀ b : ℕ, y ≤ F (3^b*k) / ((3^b*k : ℕ) : ℝ)) : y ≤ x := by
  by_contra! hy
  have jy : 0 < (j : ℝ) := by positivity
  have ky : 0 < (k : ℝ) := by positivity
  have hpos := hx.trans hy
  obtain ⟨a, b, hab, hba⟩ := log_dense (Real.log k - Real.log j)
    (Real.log k - Real.log j + Real.log y - Real.log x)
    (by linarith [Real.log_lt_log hx hy])
  let J := 2^a*j
  let K := 3^b*k
  have hJ : 0 < (J : ℝ) := by unfold J; positivity
  have hK : 0 < (K : ℝ) := by unfold K; positivity
  have eJ : Real.log J = a * Real.log 2 + Real.log j := by
    unfold J
    push_cast
    rw [Real.log_mul (by positivity) jy.ne', Real.log_pow]
  have eK : Real.log K = b * Real.log 3 + Real.log k := by
    unfold K
    push_cast
    rw [Real.log_mul (by positivity) ky.ne', Real.log_pow]
  have hkj : K ≤ J := Nat.cast_le.mp ((Real.log_le_log_iff hK hJ).mp (by linarith))
  have lt : x * J < y * K := by
    apply (Real.log_lt_log_iff (mul_pos hx hJ) (mul_pos hpos hK)).mp
    rw [Real.log_mul hx.ne' hJ.ne', Real.log_mul hpos.ne' hK.ne']
    linarith
  exact lt.not_ge (((le_div_iff₀ hK).mp (hl b)).trans
    ((hF K J (Nat.cast_pos.mp hK) hkj).trans ((div_le_iff₀ hJ).mp (hu a))))

private theorem iterate_bound (v : ℕ → ℝ) (d N : ℕ) (hd : 0 < d)
    (step : ∀ n ≥ N, v (d*n) ≤ v n) (j : ℕ) (hj : N ≤ j) (a : ℕ) :
    v (d^a*j) ≤ v j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact (step _ (hj.trans (Nat.le_mul_of_pos_left j (pow_pos hd a)))).trans ih

/-- Restrict each complete subgraph along the inclusion of smaller indices. -/
private theorem restrict_size {m n N : ℕ} (hmn : m ≤ n)
    (h : ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin n)).IsContained C ∨
      (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ) :
    ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin m)).IsContained C ∨
      (⊤ : SimpleGraph (Fin m)).IsContained Cᶜ := by
  have inc : (⊤ : SimpleGraph (Fin m)).IsContained (⊤ : SimpleGraph (Fin n)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hmn)).isContained
  exact fun C => (h C).imp inc.trans inc.trans

/-- A vanishing correction makes normalized growth nonincreasing under doubling. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (diagonalRamsey (2*n) : ℝ) / ((2*n : ℕ) : ℝ) + e (2*n) ≤
      Real.log (diagonalRamsey n : ℝ) / (n : ℝ) + e n

/-- An independent vanishing correction makes normalized growth nondecreasing
under tripling. -/
def H2 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    Real.log (diagonalRamsey n : ℝ) / (n : ℝ) + e n ≤
      Real.log (diagonalRamsey (3*n) : ℝ) / ((3*n : ℕ) : ℝ) + e (3*n)

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R1.H2 := by
  rintro ⟨e, he, h₂⟩ ⟨f, hf, h₃⟩ m
  let S (n : ℕ) := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin n)).IsContained C ∨ (⊤ : SimpleGraph (Fin n)).IsContained Cᶜ}
  -- Deal explicitly with the empty-set convention for the infimum.
  by_cases hex : ∀ n, (S n).Nonempty
  case neg =>
    obtain ⟨n, hn⟩ := not_forall.mp hex
    have hz (k : ℕ) (hk : n ≤ k) : diagonalRamsey k = 0 := by
      apply Nat.sInf_eq_zero.mpr
      right
      exact Set.eq_empty_iff_forall_notMem.mpr fun N h => hn ⟨N, restrict_size hk h⟩
    refine ⟨n, fun j k hj hk => ?_⟩
    rw [hz j hj, hz k hk]
    simp
    positivity
  let F (n : ℕ) := Real.log (diagonalRamsey n : ℝ)
  let u (n : ℕ) := F n / n
  have hF (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : F i ≤ F j := by
    have pos : 0 < diagonalRamsey i := by
      by_contra! h
      have hz : 0 ∈ S i := (Nat.eq_zero_of_le_zero h) ▸
        (show diagonalRamsey i ∈ S i from Nat.sInf_mem (hex i))
      rcases hz (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
        obtain ⟨g⟩ := hc <;> exact Fin.elim0 (g ⟨0, hi⟩)
    have le : diagonalRamsey i ≤ diagonalRamsey j :=
      Nat.sInf_le (restrict_size hij (Nat.sInf_mem (hex j)))
    exact Real.log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le)
  let δ := 1 / ((m : ℝ) + 1) / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((((eventually_ge_atTop (1 : ℕ)).and h₂).and h₃).and
      (he.eventually (Metric.ball_mem_nhds _ hδ))).and
      (hf.eventually (Metric.ball_mem_nhds _ hδ)))
  have pos (j : ℕ) (hj : N ≤ j) : 0 < j := (hN j hj).1.1.1.1
  have ce (j : ℕ) (hj : N ≤ j) : |e j| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (hN j hj).1.2
  have cf (j : ℕ) (hj : N ≤ j) : |f j| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using (hN j hj).2
  have bound (j k : ℕ) (hj : N ≤ j) (hk : N ≤ k) : u k - 2*δ ≤ u j + 2*δ := by
    have hu : 0 ≤ u j := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    apply compare_orbits F hF j k (pos j hj) (pos k hk) _ _ (by positivity)
    · intro a
      have it := iterate_bound (fun n => u n + e n) 2 N (by decide)
        (fun n hn => (hN n hn).1.1.1.2) j hj a
      have hja := hj.trans (Nat.le_mul_of_pos_left j (by positivity : 0 < (2 : ℕ)^a))
      change u (2^a*j) ≤ _
      linarith [(abs_lt.mp (ce j hj)).2, (abs_lt.mp (ce _ hja)).1]
    · intro b
      have it := iterate_bound (fun n => -(u n + f n)) 3 N (by decide)
        (fun n hn => neg_le_neg (hN n hn).1.1.2) k hk b
      have hkb := hk.trans (Nat.le_mul_of_pos_left k (by positivity : 0 < (3 : ℕ)^b))
      change _ ≤ u (3^b*k)
      linarith [(abs_lt.mp (cf k hk)).1, (abs_lt.mp (cf _ hkb)).2]
  refine ⟨N, fun j k hj hk => ?_⟩
  change |u j - u k| ≤ _
  have h₁ := bound j k hj hk
  have h₂' := bound k j hk hj
  unfold δ at h₁ h₂'
  apply abs_le.mpr
  constructor <;> linarith

end OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R3
