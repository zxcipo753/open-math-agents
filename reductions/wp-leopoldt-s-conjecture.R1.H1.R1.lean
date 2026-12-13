import OMAReductions.R_wp_leopoldt_s_conjecture_R1

/-!
Substantial reduction of the abelian branch of Leopoldt's conjecture
(`wp-leopoldt-s-conjecture.R1.H1`):

Unconditionally proved in this file:
1. Existence of a finite place `v` of `K` above any rational prime `p`.
2. Finiteness of the residue field of `v.adicCompletionIntegers K` (via surjection from
   `𝓞 K ⧸ v.asIdeal`), yielding `2 ≤ q` and `‖x ^ (q - 1) - 1‖ < 1` for every global unit `u`.
3. Convergence of the p-adic logarithm series on the open unit disk `{y | ‖y‖ < 1}` in
   `v.adicCompletion K`.
4. Exact power law `logSeries ((1 + y) ^ p - 1) = p * logSeries y` via the exact polynomial
   derivative identity
   `(1 + X) * d/dX (L_N((1 + X)^p - 1) - p * L_N(X)) = (-1)^N * p * (X^N - ((1 + X)^p - 1)^N)`
   and ultrametric decay of tail coefficients.
5. Ultrametric dominance on `{0 < ‖y‖ < ‖(p : K_v)‖}`: `‖logSeries y‖ = ‖y‖ ≠ 0`, and hence
   `localLog v.val u ≠ 0` for every global unit `u` of infinite order.
6. Unconditional proof of Leopoldt's conjecture for `m = 1` (discharging all unit-rank-1
   abelian number fields, in particular all real quadratic fields).
7. Dirichlet unit-rank upper bound `m ≤ NumberField.Units.rank K` for any ℤ-independent family
   `u : Fin m → (𝓞 K)ˣ`.

The remaining abelian cases (`2 ≤ m ≤ Units.rank K`) are split into `m = 2` (two-logarithm
linear forms, H1) and `3 ≤ m` (higher unit-rank abelian fields, H2).
-/

namespace OMA.R_wp_leopoldt_s_conjecture_R1_H1_R1

open NumberField IsDedekindDomain OMA.S_wp_leopoldt_s_conjecture
open scoped BigOperators WithZero NNReal

private lemma charZero_adicCompletion (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (RingHom.injective (algebraMap K (v.adicCompletion K)))

private lemma val_le_one_of_norm_le_one (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {w : v.adicCompletion K} (hw : ‖w‖ ≤ 1) :
    Valued.v w ≤ 1 := by
  rw [FinitePlace.norm_def] at hw
  by_contra hgt
  push Not at hgt
  have h1 := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hgt
  have h2 : (1 : ℝ) < (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
      (Valued.v w) : ℝ) := by exact_mod_cast (by simpa using h1)
  linarith

private lemma val_lt_one_of_norm_lt_one (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {w : v.adicCompletion K} (hw : ‖w‖ < 1) :
    Valued.v w < 1 := by
  rw [FinitePlace.norm_def] at hw
  by_contra hge
  push Not at hge
  have h1 := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hge
  have h2 : (1 : ℝ) ≤ (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
      (Valued.v w) : ℝ) := by exact_mod_cast (by simpa using h1)
  linarith

private lemma norm_le_one_of_val_le_one (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {w : v.adicCompletion K} (hw : Valued.v w ≤ 1) :
    ‖w‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  have h1 := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hw
  exact_mod_cast (by simpa using h1 :
    WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (Valued.v w) ≤ 1)

private lemma norm_lt_one_of_val_lt_one (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {w : v.adicCompletion K} (hw : Valued.v w < 1) :
    ‖w‖ < 1 := by
  rw [FinitePlace.norm_def]
  have h1 := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hw
  exact_mod_cast (by simpa using h1 :
    WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (Valued.v w) < 1)

private lemma exists_placeAbove (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Nonempty (PlaceAbove K p) := by
  have hp : p.Prime := Fact.out
  have hnot_top : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    have hnorm := congrArg (Algebra.norm ℤ) hu
    have h1 : IsUnit (Algebra.norm ℤ (p : 𝓞 K)) := by
      rw [← hnorm]
      exact u.isUnit.map (Algebra.norm ℤ)
    have h2 : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
      simpa using (Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) (p : ℤ))
    rw [h2] at h1
    have hpos : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have hge : (2 : ℤ) ≤ (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      calc
        (2 : ℤ) = 2 ^ 1 := by ring
        _ ≤ (p : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) hp2 1
        _ ≤ (p : ℤ) ^ Module.finrank ℤ (𝓞 K) := pow_le_pow_right₀ (by omega) hpos
    rcases Int.isUnit_iff.mp h1 with h | h <;> omega
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hnot_top
  have hpM : (p : 𝓞 K) ∈ M := hle (Ideal.subset_span rfl)
  have hMne : M ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hpM
    have : ((p : ℕ) : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact this hpM
  exact ⟨⟨⟨M, hMmax.isPrime, hMne⟩, hpM⟩⟩

private lemma finite_residueField_adicCompletionIntegers
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  let toInt : 𝓞 K →+* v.adicCompletionIntegers K :=
    { toFun := fun a => ⟨algebraMap K (v.adicCompletion K) (a : K), by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        exact val_le_one_of_norm_le_one K v (FinitePlace.norm_le_one (v := v) K a)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp toInt
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
    have hdense : DenseRange (FinitePlace.embedding (K := K) v) := by
      have hhomeo : Continuous (HeightOneSpectrum.adicCompletion.equiv K v).symm :=
        (HeightOneSpectrum.adicCompletion.isUniformInducing_toCompletion K v).isInducing.continuous_iff.mpr
          continuous_id
      have h1 : DenseRange ((UniformSpace.Completion.coe' : WithVal (v.valuation K) → _) ∘
          (WithVal.equiv (v.valuation K)).symm) :=
        UniformSpace.Completion.denseRange_coe.comp
          (WithVal.equiv (v.valuation K)).symm.surjective.denseRange
          (UniformSpace.Completion.continuous_coe _)
      have h2 := (HeightOneSpectrum.adicCompletion.equiv K v).symm.surjective.denseRange.comp h1 hhomeo
      exact h2
    have hopen : IsOpen {w : v.adicCompletion K | ‖w - (y : v.adicCompletion K)‖ < 1} :=
      isOpen_lt (continuous_sub_right _).norm continuous_const
    have hne : ({w : v.adicCompletion K | ‖w - (y : v.adicCompletion K)‖ < 1}).Nonempty :=
      ⟨y, by simp⟩
    obtain ⟨_, hk, k, rfl⟩ := hdense.inter_open_nonempty _ hopen hne
    have hsub1 : Valued.v (FinitePlace.embedding v k - (y : v.adicCompletion K)) < 1 :=
      val_lt_one_of_norm_lt_one K v hk
    have hy_le : Valued.v (y : v.adicCompletion K) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp y.2
    have hvk_comp : Valued.v (FinitePlace.embedding v k) ≤ 1 := by
      have hsum := Valuation.map_add_le_max' (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        (FinitePlace.embedding v k - (y : v.adicCompletion K)) (y : v.adicCompletion K)
      simpa [sub_add_cancel] using le_trans hsum (max_le hsub1.le hy_le)
    have hnorm_k : ‖FinitePlace.embedding v k‖ ≤ 1 := norm_le_one_of_val_le_one K v hvk_comp
    have hvk_le : v.valuation K k ≤ 1 := by
      rw [FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def] at hnorm_k
      by_contra hgt
      push Not at hgt
      have h1 := (WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hgt
      have h2 : (1 : ℝ) < (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K k) : ℝ) := by exact_mod_cast (by simpa using h1)
      linarith
    obtain ⟨a, ha_val⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hvk_le 1
    refine ⟨a, ?_⟩
    change IsLocalRing.residue (v.adicCompletionIntegers K) (toInt a) =
      IsLocalRing.residue (v.adicCompletionIntegers K) y
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    unfold HeightOneSpectrum.adicCompletionIntegers
    rw [Valuation.mem_maximalIdeal_iff]
    have hvk_diff : Valued.v (FinitePlace.embedding v (algebraMap (𝓞 K) K a - k)) < 1 := by
      have hnorm_diff : ‖FinitePlace.embedding v (algebraMap (𝓞 K) K a - k)‖ < 1 := by
        rw [FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
        have h1 := (WithZeroMulInt.toNNReal_strictMono
          (HeightOneSpectrum.one_lt_absNorm_nnreal v)) (by simpa using ha_val)
        exact_mod_cast (by simpa using h1 :
          WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
            (v.valuation K (algebraMap (𝓞 K) K a - k)) < 1)
      exact val_lt_one_of_norm_lt_one K v hnorm_diff
    change Valued.v (FinitePlace.embedding v (algebraMap (𝓞 K) K a) -
      (y : v.adicCompletion K)) < 1
    have heq : FinitePlace.embedding v (algebraMap (𝓞 K) K a) - (y : v.adicCompletion K) =
        FinitePlace.embedding v (algebraMap (𝓞 K) K a - k) +
          (FinitePlace.embedding v k - (y : v.adicCompletion K)) := by
      rw [map_sub]; ring
    rw [heq]
    exact lt_of_le_of_lt
      (Valuation.map_add_le_max' (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) _ _)
      (max_lt hvk_diff hsub1)
  let ψ : (𝓞 K ⧸ v.asIdeal) →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    Ideal.Quotient.lift v.asIdeal φ (fun a ha => by
      change IsLocalRing.residue (v.adicCompletionIntegers K) (toInt a) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      unfold HeightOneSpectrum.adicCompletionIntegers
      rw [Valuation.mem_maximalIdeal_iff]
      exact val_lt_one_of_norm_lt_one K v ((FinitePlace.norm_lt_one_iff_mem (v := v) K a).mpr ha))
  have hψ_surj : Function.Surjective ψ := fun r => by
    obtain ⟨a, rfl⟩ := hsurj r
    exact ⟨Ideal.Quotient.mk v.asIdeal a, rfl⟩
  exact Finite.of_surjective ψ hψ_surj

private lemma nat_val_ge_pow_padicValNat
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (n : ℕ) (hn : 0 < n) :
    ‖(p : v.val.adicCompletion K)‖ ^ padicValNat p n ≤ ‖(n : v.val.adicCompletion K)‖ := by
  have hp : p.Prime := Fact.out
  let m : ℕ := n / p ^ padicValNat p n
  have hm : n = p ^ padicValNat p n * m := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hndvd : ¬ p ∣ m := by
    intro hdvd
    have h1 : p ^ (padicValNat p n + 1) ∣ n :=
      calc
        p ^ (padicValNat p n + 1) = p ^ padicValNat p n * p := pow_succ _ _
        _ ∣ p ^ padicValNat p n * m := Nat.mul_dvd_mul_left _ hdvd
        _ = n := hm.symm
    have h2 := (padicValNat_dvd_iff_le hn.ne').mp h1
    omega
  have hm_not_mem : (m : 𝓞 K) ∉ v.val.asIdeal := by
    intro hmem
    have hcop : IsCoprime (p : ℤ) (m : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
      simpa using h1
    obtain ⟨r, s, hrs⟩ := hcop
    have h1mem : (1 : 𝓞 K) ∈ v.val.asIdeal := by
      have hcast : (r : 𝓞 K) * (p : 𝓞 K) + (s : 𝓞 K) * (m : 𝓞 K) = 1 := by
        exact_mod_cast hrs
      rw [← hcast]
      exact v.val.asIdeal.add_mem (v.val.asIdeal.mul_mem_left _ v.2)
        (v.val.asIdeal.mul_mem_left _ hmem)
    exact v.val.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  have hnm : ‖(m : v.val.adicCompletion K)‖ = 1 := by
    have h := (FinitePlace.norm_eq_one_iff_notMem (v := v.val) K (m : 𝓞 K)).mpr hm_not_mem
    simpa [FinitePlace.embedding] using h
  have hcast_n : (n : v.val.adicCompletion K) =
      (p : v.val.adicCompletion K) ^ padicValNat p n * (m : v.val.adicCompletion K) := by
    conv_lhs => rw [hm]
    push_cast
    rfl
  rw [hcast_n, norm_mul, norm_pow, hnm, mul_one]

private lemma norm_prime_lt_one
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p) :
    ‖(p : v.val.adicCompletion K)‖ < 1 := by
  have h := (FinitePlace.norm_lt_one_iff_mem (v := v.val) K (p : 𝓞 K)).mpr v.2
  simpa [FinitePlace.embedding] using h

private lemma norm_prime_pos
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p) :
    0 < ‖(p : v.val.adicCompletion K)‖ := by
  have : CharZero (v.val.adicCompletion K) := charZero_adicCompletion K v.val
  have hp : p.Prime := Fact.out
  exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma padicValNat_le_of_pos (p n : ℕ) (hp : 2 ≤ p) (hn : 0 < n) :
    padicValNat p n ≤ n - 1 := by
  have h1 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd hn pow_padicValNat_dvd
  have h2 : padicValNat p n + 1 ≤ 2 ^ padicValNat p n := by
    induction padicValNat p n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  have h3 : 2 ^ padicValNat p n ≤ p ^ padicValNat p n := Nat.pow_le_pow_left hp _
  omega

private lemma norm_logTerm_le
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (y : v.val.adicCompletion K) (k : ℕ) :
    ‖(-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : v.val.adicCompletion K)‖ ≤
      ‖y‖ ^ (k + 1) / ‖(p : v.val.adicCompletion K)‖ ^ (Nat.log p (k + 1)) := by
  have hp : p.Prime := Fact.out
  have hval := nat_val_ge_pow_padicValNat K p v (k + 1) (Nat.succ_pos k)
  have hlog : padicValNat p (k + 1) ≤ Nat.log p (k + 1) := by
    have hdvd : p ^ padicValNat p (k + 1) ≤ k + 1 :=
      Nat.le_of_dvd (Nat.succ_pos k) pow_padicValNat_dvd
    exact (Nat.le_log_iff_pow_le hp.one_lt (Nat.succ_ne_zero k)).mpr hdvd
  have hple : ‖(p : v.val.adicCompletion K)‖ ^ Nat.log p (k + 1) ≤
      ‖(p : v.val.adicCompletion K)‖ ^ padicValNat p (k + 1) :=
    pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one K p v).le hlog
  have hden_ge : ‖(p : v.val.adicCompletion K)‖ ^ Nat.log p (k + 1) ≤
      ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖ := le_trans hple hval
  have hpow_pos : 0 < ‖(p : v.val.adicCompletion K)‖ ^ Nat.log p (k + 1) :=
    pow_pos (norm_prime_pos K p v) _
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg y) _) hpow_pos hden_ge

private lemma isNonarchimedean_norm_adicCompletion
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a b : v.adicCompletion K) :
    ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, FinitePlace.norm_def]
  have htri := Valuation.map_add_le_max' (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) a b
  have hmono := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone
  have h1 := hmono htri
  rw [Monotone.map_max hmono] at h1
  exact_mod_cast h1

private lemma norm_finset_sum_le
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {ι : Type*} (s : Finset ι) (f : ι → v.adicCompletion K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (isNonarchimedean_norm_adicCompletion K v _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma summable_logTerm
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (y : v.val.adicCompletion K) (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ =>
      (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : v.val.adicCompletion K)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖(p : v.val.adicCompletion K)‖⁻¹ ≤ (p : ℝ) ^ M := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖(p : v.val.adicCompletion K)‖⁻¹ hp1
    exact ⟨M, hM.le⟩
  refine Summable.of_norm_bounded (g := fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ M * ‖y‖ ^ (k + 1)) ?_ ?_
  · have hsum : Summable (fun k : ℕ => ((k : ℝ) ^ M) * ‖y‖ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one M
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] using hy)
    have hshift := (summable_nat_add_iff 1).mpr hsum
    simpa [Nat.cast_add, Nat.cast_one] using hshift
  · intro k
    refine le_trans (norm_logTerm_le K p v y k) ?_
    rw [div_eq_mul_inv, mul_comm, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg y) _)
    calc
      (‖(p : v.val.adicCompletion K)‖⁻¹) ^ Nat.log p (k + 1)
          ≤ ((p : ℝ) ^ M) ^ Nat.log p (k + 1) := pow_le_pow_left₀ (by positivity) hM _
      _ = ((p : ℝ) ^ Nat.log p (k + 1)) ^ M := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ M := by
            refine pow_le_pow_left₀ (by positivity) ?_ M
            have hle : p ^ Nat.log p (k + 1) ≤ k + 1 :=
              Nat.pow_log_le_self p (Nat.succ_ne_zero k)
            exact_mod_cast hle

private lemma geom_poly_id (N : ℕ) (A : Polynomial ℚ) :
    (1 + A) * (∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * A ^ k) =
      1 - Polynomial.C ((-1 : ℚ) ^ N) * A ^ N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [pow_succ, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_1]
    ring

private lemma logPoly_deriv_identity (p N : ℕ) :
    let L : Polynomial ℚ :=
      ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ (k + 1)
    let Q : Polynomial ℚ := (1 + Polynomial.X) ^ p - 1
    (1 + Polynomial.X) * Polynomial.derivative (L.comp Q - Polynomial.C (p : ℚ) * L) =
      Polynomial.C ((-1 : ℚ) ^ N * (p : ℚ)) * (Polynomial.X ^ N - Q ^ N) := by
  intro L Q
  have hderiv_L : Polynomial.derivative L =
      ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
    dsimp [L]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel]
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 1
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  have h1 : (1 + Polynomial.X) * Polynomial.derivative L =
      1 - Polynomial.C ((-1 : ℚ) ^ N) * Polynomial.X ^ N := by
    rw [hderiv_L]
    exact geom_poly_id N Polynomial.X
  have hderiv_Q : Polynomial.derivative Q =
      Polynomial.C (p : ℚ) * (1 + Polynomial.X) ^ (p - 1) := by
    dsimp [Q]
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, Polynomial.derivative_pow]
    simp [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X]
  have h2 : (1 + Polynomial.X) * Polynomial.derivative (L.comp Q) =
      Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Q ^ N) := by
    rw [Polynomial.derivative_comp, hderiv_Q]
    have hcomp_deriv : (Polynomial.derivative L).comp Q =
        ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * Q ^ k := by
      rw [hderiv_L, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.mul_comp, Polynomial.pow_comp]
    rw [hcomp_deriv]
    by_cases hp0 : p = 0
    · subst hp0; simp [Q]
    · have hpow : (1 + Polynomial.X : Polynomial ℚ) * (1 + Polynomial.X) ^ (p - 1) = 1 + Q := by
        dsimp [Q]
        have hp1 : 1 + (p - 1) = p := by omega
        calc
          (1 + Polynomial.X : Polynomial ℚ) * (1 + Polynomial.X) ^ (p - 1)
              = (1 + Polynomial.X) ^ (1 + (p - 1)) := by rw [pow_add, pow_one]
          _ = (1 + Polynomial.X) ^ p := by rw [hp1]
          _ = 1 + ((1 + Polynomial.X) ^ p - 1) := by ring
      calc
        (1 + Polynomial.X) *
            ((Polynomial.C (p : ℚ) * (1 + Polynomial.X) ^ (p - 1)) *
              (∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * Q ^ k))
            = Polynomial.C (p : ℚ) *
              (((1 + Polynomial.X) * (1 + Polynomial.X) ^ (p - 1)) *
                (∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * Q ^ k)) := by ring
        _ = Polynomial.C (p : ℚ) *
              ((1 + Q) * (∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k) * Q ^ k)) := by
            rw [hpow]
        _ = Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Q ^ N) := by
            rw [geom_poly_id N Q]
  rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, mul_sub, h2]
  calc
    Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Q ^ N) -
        (1 + Polynomial.X) * (Polynomial.C (p : ℚ) * Polynomial.derivative L)
        = Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Q ^ N) -
            Polynomial.C (p : ℚ) * ((1 + Polynomial.X) * Polynomial.derivative L) := by ring
    _ = Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Q ^ N) -
          Polynomial.C (p : ℚ) * (1 - Polynomial.C ((-1 : ℚ) ^ N) * Polynomial.X ^ N) := by
        rw [h1]
    _ = Polynomial.C ((-1 : ℚ) ^ N * (p : ℚ)) * (Polynomial.X ^ N - Q ^ N) := by
        rw [Polynomial.C_mul]; ring

private lemma logPoly_coeff_eq_zero (p N : ℕ) :
    let L : Polynomial ℚ :=
      ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ (k + 1)
    let Q : Polynomial ℚ := (1 + Polynomial.X) ^ p - 1
    let R : Polynomial ℚ := L.comp Q - Polynomial.C (p : ℚ) * L
    ∀ j ≤ N, R.coeff j = 0 := by
  intro L Q R
  have hQ0 : Q.coeff 0 = 0 := by
    dsimp [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    simp
  have hXdvdQ : Polynomial.X ∣ Q := by
    rw [Polynomial.X_dvd_iff]
    exact hQ0
  have hXNdvd : Polynomial.X ^ N ∣ (Polynomial.X ^ N - Q ^ N) :=
    dvd_sub (dvd_refl _) (pow_dvd_pow_of_dvd hXdvdQ N)
  have hderiv_zero : ∀ d < N, (Polynomial.derivative R).coeff d = 0 := by
    intro d hd
    induction d using Nat.strongRecOn with
    | ind d ih =>
      have hid := logPoly_deriv_identity p N
      have hcoeff : ((1 + Polynomial.X) * Polynomial.derivative R).coeff d = 0 := by
        change ((1 + Polynomial.X) * Polynomial.derivative (L.comp Q - Polynomial.C (p : ℚ) * L)).coeff d = 0
        rw [hid]
        obtain ⟨S, hS⟩ := hXNdvd
        rw [hS, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, Polynomial.coeff_X_pow_mul']
        simp [Nat.not_le.mpr hd]
      cases d with
      | zero =>
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero] at hcoeff
        linarith
      | succ m =>
        have hexp : ((1 + Polynomial.X) * Polynomial.derivative R).coeff (m + 1) =
            (Polynomial.derivative R).coeff (m + 1) + (Polynomial.derivative R).coeff m := by
          rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
        rw [hexp] at hcoeff
        have hprev : (Polynomial.derivative R).coeff m = 0 := ih m (by omega) (by omega)
        linarith
  intro j hj
  cases j with
  | zero =>
    have hL0 : L.eval 0 = 0 := by
      dsimp [L]
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun k _ => by simp
    have hQ0' : Q.eval 0 = 0 := by
      dsimp [Q]; simp
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [R]
    rw [Polynomial.eval_sub, Polynomial.eval_comp, hQ0', hL0, Polynomial.eval_mul, hL0]
    ring
  | succ m =>
    have h1 : (Polynomial.derivative R).coeff m = R.coeff (m + 1) * ((m : ℚ) + 1) :=
      Polynomial.coeff_derivative R m
    have h2 : (Polynomial.derivative R).coeff m = 0 := hderiv_zero m (by omega)
    rw [h2] at h1
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1.symm).resolve_right hne

private lemma norm_int_adicCompletion_le_one
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℤ) :
    ‖(a : v.adicCompletion K)‖ ≤ 1 := by
  have h := FinitePlace.norm_le_one (v := v) K (a : 𝓞 K)
  simpa [FinitePlace.embedding] using h

private lemma norm_nat_adicCompletion_le_one
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ) :
    ‖(a : v.adicCompletion K)‖ ≤ 1 := by
  have h := FinitePlace.norm_le_one (v := v) K (a : 𝓞 K)
  simpa [FinitePlace.embedding] using h

private lemma norm_inv_nat_le_pow
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    {M N k : ℕ} (hM : ‖(p : v.val.adicCompletion K)‖⁻¹ ≤ (p : ℝ) ^ M)
    (hN0 : N ≠ 0) (hk : k < N) :
    ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖⁻¹ ≤ (N : ℝ) ^ M := by
  have hp : p.Prime := Fact.out
  have hp_pos := norm_prime_pos K p v
  have hp_lt := norm_prime_lt_one K p v
  have hval := nat_val_ge_pow_padicValNat K p v (k + 1) (Nat.succ_pos k)
  have hlog : padicValNat p (k + 1) ≤ Nat.log p N := by
    have hdvd : p ^ padicValNat p (k + 1) ≤ N :=
      le_trans (Nat.le_of_dvd (Nat.succ_pos k) pow_padicValNat_dvd) (by omega)
    exact (Nat.le_log_iff_pow_le hp.one_lt hN0).mpr hdvd
  have hden_ge : ‖(p : v.val.adicCompletion K)‖ ^ Nat.log p N ≤
      ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖ :=
    le_trans (pow_le_pow_of_le_one (norm_nonneg _) hp_lt.le hlog) hval
  have hinv_le : ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖⁻¹ ≤
      (‖(p : v.val.adicCompletion K)‖⁻¹) ^ Nat.log p N := by
    rw [inv_pow]
    exact inv_anti₀ (pow_pos hp_pos _) hden_ge
  refine le_trans hinv_le ?_
  calc
    (‖(p : v.val.adicCompletion K)‖⁻¹) ^ Nat.log p N
        ≤ ((p : ℝ) ^ M) ^ Nat.log p N := pow_le_pow_left₀ (by positivity) hM _
    _ = ((p : ℝ) ^ Nat.log p N) ^ M := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (N : ℝ) ^ M := by
          refine pow_le_pow_left₀ (by positivity) ?_ M
          exact_mod_cast (Nat.pow_log_le_self p hN0)

private lemma norm_sum_intCoeff_div_le
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    {M N : ℕ} (hM : ‖(p : v.val.adicCompletion K)‖⁻¹ ≤ (p : ℝ) ^ M)
    (hN0 : N ≠ 0) (c : ℕ → ℤ) :
    ‖(algebraMap ℚ (v.val.adicCompletion K))
      (∑ k ∈ Finset.range N, ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (c k : ℚ))‖ ≤ (N : ℝ) ^ M := by
  rw [map_sum]
  refine norm_finset_sum_le K v.val _ _ (by positivity) fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hcast :
      (algebraMap ℚ (v.val.adicCompletion K)) (((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (c k : ℚ)) =
        (-1 : v.val.adicCompletion K) ^ k * (((k + 1 : ℕ) : v.val.adicCompletion K))⁻¹ *
          ((c k : ℤ) : v.val.adicCompletion K) := by
    simp only [div_eq_mul_inv, map_mul, map_inv₀, map_pow, map_neg, map_one, map_add, map_natCast,
      map_intCast, Nat.cast_add, Nat.cast_one]
  rw [hcast, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv]
  have hint := norm_int_adicCompletion_le_one K v.val (c k)
  have hinv := norm_inv_nat_le_pow K p v hM hN0 hk
  calc
    ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖⁻¹ * ‖((c k : ℤ) : v.val.adicCompletion K)‖
        ≤ ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖⁻¹ := mul_one _
    _ ≤ (N : ℝ) ^ M := hinv

private lemma norm_logPoly_coeff_le
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    {M N : ℕ} (hM : ‖(p : v.val.adicCompletion K)‖⁻¹ ≤ (p : ℝ) ^ M)
    (hN0 : N ≠ 0) (j : ℕ) :
    let L : Polynomial ℚ :=
      ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ (k + 1)
    let Q : Polynomial ℚ := (1 + Polynomial.X) ^ p - 1
    let R : Polynomial ℚ := L.comp Q - Polynomial.C (p : ℚ) * L
    ‖(algebraMap ℚ (v.val.adicCompletion K)) (R.coeff j)‖ ≤ (N : ℝ) ^ M := by
  intro L Q R
  let QZ : Polynomial ℤ := (1 + Polynomial.X) ^ p - 1
  have hQmap : Q = QZ.map (Int.castRingHom ℚ) := by
    dsimp [Q, QZ]; simp
  have hRcoeff : R.coeff j =
      (∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * ((QZ ^ (k + 1)).coeff j : ℚ)) -
      (p : ℚ) * (∑ k ∈ Finset.range N,
        ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * ((Polynomial.X ^ (k + 1) : Polynomial ℤ).coeff j : ℚ)) := by
    dsimp [R, L]
    rw [Polynomial.coeff_sub, Polynomial.sum_comp, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, hQmap, ← Polynomial.map_pow, Polynomial.coeff_map]
      simp
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      split_ifs <;> simp
  rw [hRcoeff, map_sub, map_mul, sub_eq_add_neg]
  refine le_trans (isNonarchimedean_norm_adicCompletion K v.val _ _) (max_le ?_ ?_)
  · exact norm_sum_intCoeff_div_le K p v hM hN0 (fun k => (QZ ^ (k + 1)).coeff j)
  · rw [norm_neg, norm_mul]
    have hp1 : ‖(algebraMap ℚ (v.val.adicCompletion K)) (p : ℚ)‖ ≤ 1 := by
      simpa using (norm_prime_lt_one K p v).le
    refine le_trans (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)) ?_
    rw [one_mul]
    exact norm_sum_intCoeff_div_le K p v hM hN0
      (fun k => (Polynomial.X ^ (k + 1) : Polynomial ℤ).coeff j)

private lemma logSeries_pow_prime
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (y : v.val.adicCompletion K) (hy : ‖y‖ < 1) :
    (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) =
      (p : v.val.adicCompletion K) *
        (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) := by
  have hp : p.Prime := Fact.out
  have h1y_norm : ‖(1 + y) ^ p - 1‖ < 1 := by
    have hexp : (1 + y) ^ p - 1 =
        ∑ j ∈ Finset.Icc 1 p, (p.choose j : v.val.adicCompletion K) * y ^ j := by
      have hb := add_pow y 1 p
      rw [add_comm y 1] at hb
      rw [hb, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_right]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; ring
    rw [hexp]
    refine lt_of_le_of_lt (norm_finset_sum_le K v.val _ _ (norm_nonneg y) fun j hj => ?_) hy
    rw [Finset.mem_Icc] at hj
    rw [norm_mul, norm_pow]
    have hch : ‖(p.choose j : v.val.adicCompletion K)‖ ≤ 1 :=
      norm_nat_adicCompletion_le_one K v.val (p.choose j)
    have hpow : ‖y‖ ^ j ≤ ‖y‖ := by
      calc ‖y‖ ^ j ≤ ‖y‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg y) hy.le hj.1
        _ = ‖y‖ := pow_one _
    exact le_trans (mul_le_mul hch hpow (pow_nonneg (norm_nonneg y) _) zero_le_one) (by linarith)
  have hsum1 := summable_logTerm K p v ((1 + y) ^ p - 1) h1y_norm
  have hsum2 := summable_logTerm K p v y hy
  have ht1 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) Filter.atTop
      (nhds (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K))) :=
    hsum1.hasSum.tendsto_sum_nat
  have ht2 : Filter.Tendsto (fun N : ℕ => (p : v.val.adicCompletion K) *
      ∑ k ∈ Finset.range N,
      (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) Filter.atTop
      (nhds ((p : v.val.adicCompletion K) *
        ∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K))) :=
    (hsum2.hasSum.tendsto_sum_nat).const_mul _
  have hdiff_tendsto : Filter.Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N,
        (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) -
      (p : v.val.adicCompletion K) *
        ∑ k ∈ Finset.range N,
          (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
            ((k + 1 : ℕ) : v.val.adicCompletion K)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ‖(p : v.val.adicCompletion K)‖⁻¹ ≤ (p : ℝ) ^ M := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖(p : v.val.adicCompletion K)‖⁻¹ hp1
      exact ⟨M, hM.le⟩
    have hbound_zero : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ M) * ‖y‖ ^ (N + 1)) Filter.atTop (nhds 0) := by
      have hsum : Summable (fun N : ℕ => ((N : ℝ) ^ M) * ‖y‖ ^ N) :=
        summable_pow_mul_geometric_of_norm_lt_one M
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] using hy)
      have h0 := hsum.tendsto_atTop_zero
      have h0' : Filter.Tendsto (fun N : ℕ => (((N : ℝ) ^ M) * ‖y‖ ^ N) * ‖y‖) Filter.atTop (nhds (0 * ‖y‖)) :=
        h0.mul_const ‖y‖
      simpa [pow_succ, mul_assoc] using h0'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound_zero
    by_cases hN0 : N = 0
    · subst hN0; simp; positivity
    · let L : Polynomial ℚ :=
        ∑ k ∈ Finset.range N, Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ (k + 1)
      let Q : Polynomial ℚ := (1 + Polynomial.X) ^ p - 1
      let R : Polynomial ℚ := L.comp Q - Polynomial.C (p : ℚ) * L
      have hevalR : Polynomial.aeval y R =
          (∑ k ∈ Finset.range N,
            (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
              ((k + 1 : ℕ) : v.val.adicCompletion K)) -
          (p : v.val.adicCompletion K) *
            ∑ k ∈ Finset.range N,
              (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
                ((k + 1 : ℕ) : v.val.adicCompletion K) := by
        have haevalL (w : v.val.adicCompletion K) : Polynomial.aeval w L =
            ∑ k ∈ Finset.range N,
              (-1 : v.val.adicCompletion K) ^ k * w ^ (k + 1) /
                ((k + 1 : ℕ) : v.val.adicCompletion K) := by
          dsimp [L]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            map_div₀, map_neg, map_one, map_add, map_natCast, Nat.cast_add, Nat.cast_one]
          ring
        dsimp [R]
        rw [map_sub, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, haevalL, haevalL]
        have haevalQ : Polynomial.aeval y Q = (1 + y) ^ p - 1 := by
          dsimp [Q]; simp
        rw [haevalQ]
        simp
      rw [← hevalR, Polynomial.aeval_eq_sum_range]
      refine norm_finset_sum_le K v.val _ _ (by positivity) fun j _ => ?_
      by_cases hj : j ≤ N
      · have h0 : R.coeff j = 0 := logPoly_coeff_eq_zero p N j hj
        simp [h0]; positivity
      · push Not at hj
        have hcoeff_norm := norm_logPoly_coeff_le K p v hM hN0 j
        rw [Algebra.smul_def, norm_mul, norm_pow]
        have hyj : ‖y‖ ^ j ≤ ‖y‖ ^ (N + 1) :=
          pow_le_pow_of_le_one (norm_nonneg y) hy.le (by omega)
        exact mul_le_mul hcoeff_norm hyj (pow_nonneg (norm_nonneg y) _) (by positivity)
  have hsub_tendsto := ht1.sub ht2
  have h0eq : (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * ((1 + y) ^ p - 1) ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) -
      (p : v.val.adicCompletion K) *
        (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) = 0 :=
    tendsto_nhds_unique hsub_tendsto hdiff_tendsto
  exact sub_eq_zero.mp h0eq

private lemma logSeries_ne_zero_of_norm_lt_prime
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (y : v.val.adicCompletion K) (hy0 : y ≠ 0) (hy : ‖y‖ < ‖(p : v.val.adicCompletion K)‖) :
    (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hy_lt1 : ‖y‖ < 1 := lt_trans hy (norm_prime_lt_one K p v)
  have hsum := summable_logTerm K p v y hy_lt1
  have htail_lt : ∀ k : ℕ, 1 ≤ k →
      ‖(-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) / ((k + 1 : ℕ) : v.val.adicCompletion K)‖ < ‖y‖ := by
    intro k hk
    have hval := nat_val_ge_pow_padicValNat K p v (k + 1) (Nat.succ_pos k)
    have hvp : padicValNat p (k + 1) ≤ k := by
      simpa using padicValNat_le_of_pos p (k + 1) hp.two_le (Nat.succ_pos k)
    have hden_ge : ‖(p : v.val.adicCompletion K)‖ ^ k ≤ ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖ :=
      le_trans (pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one K p v).le hvp) hval
    have hden_pos : 0 < ‖(p : v.val.adicCompletion K)‖ ^ k := pow_pos (norm_prime_pos K p v) k
    rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, pow_succ']
    have h1 : ‖y‖ * ‖y‖ ^ k / ‖((k + 1 : ℕ) : v.val.adicCompletion K)‖ ≤
        ‖y‖ * ‖y‖ ^ k / ‖(p : v.val.adicCompletion K)‖ ^ k :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg y) (pow_nonneg (norm_nonneg y) _))
        hden_pos hden_ge
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hden_pos]
    have hpow_lt : ‖y‖ ^ k < ‖(p : v.val.adicCompletion K)‖ ^ k :=
      pow_lt_pow_left₀ hy (norm_nonneg y) (by omega)
    exact mul_lt_mul_of_pos_left hpow_lt (norm_pos_iff.mpr hy0)
  have hpartial_norm : ∀ N : ℕ, 1 ≤ N →
      ‖∑ k ∈ Finset.range N,
        (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)‖ = ‖y‖ := by
    intro N hN
    have hsplit : (∑ k ∈ Finset.range N,
        (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) =
        y + ∑ k ∈ Finset.Ico 1 N,
          (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
            ((k + 1 : ℕ) : v.val.adicCompletion K) := by
      have hr : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    let T := ∑ k ∈ Finset.Ico 1 N,
      (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)
    have hT_lt : ‖T‖ < ‖y‖ := by
      by_cases hN1 : N = 1
      · subst hN1
        simp [T, norm_pos_iff.mpr hy0]
      · have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩⟩
        let M := (Finset.Ico 1 N).sup' hne fun k =>
          ‖(-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
            ((k + 1 : ℕ) : v.val.adicCompletion K)‖
        have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
          (Finset.le_sup' (f := fun k =>
            ‖(-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
              ((k + 1 : ℕ) : v.val.adicCompletion K)‖)
            (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩))
        have hT_le : ‖T‖ ≤ M := norm_finset_sum_le K v.val _ _ hM_nn fun k hk =>
          Finset.le_sup' (f := fun k =>
            ‖(-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
              ((k + 1 : ℕ) : v.val.adicCompletion K)‖) hk
        have hM_lt : M < ‖y‖ := (Finset.sup'_lt_iff hne).mpr fun k hk =>
          htail_lt k (Finset.mem_Ico.mp hk).1
        exact lt_of_le_of_lt hT_le hM_lt
    have hval_ne : Valued.v T ≠ Valued.v y := by
      intro heq
      have : ‖T‖ = ‖y‖ := by rw [FinitePlace.norm_def, FinitePlace.norm_def, heq]
      linarith
    have hval_lt : Valued.v T < Valued.v y := by
      by_contra hge
      push Not at hge
      have h1 := (WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v.val)).monotone hge
      have : ‖y‖ ≤ ‖T‖ := by
        rw [FinitePlace.norm_def, FinitePlace.norm_def]
        exact_mod_cast h1
      linarith
    have hadd := Valuation.map_add_of_distinct_val (Valued.v : Valuation (v.val.adicCompletion K) ℤᵐ⁰)
      hval_ne.symm
    rw [FinitePlace.norm_def, hadd, max_eq_left hval_lt.le, ← FinitePlace.norm_def]
  have htend : Filter.Tendsto (fun N : ℕ =>
      ‖∑ k ∈ Finset.range N,
        (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)‖) Filter.atTop
      (nhds ‖∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)‖) :=
    (hsum.hasSum.tendsto_sum_nat).norm
  have hconst : Filter.Tendsto (fun N : ℕ =>
      ‖∑ k ∈ Finset.range N,
        (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)‖) Filter.atTop (nhds ‖y‖) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨1, fun N hN => (hpartial_norm N hN).symm⟩)
  have hnorm_eq : ‖∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * y ^ (k + 1) /
      ((k + 1 : ℕ) : v.val.adicCompletion K)‖ = ‖y‖ :=
    tendsto_nhds_unique htend hconst
  intro h0
  rw [h0, norm_zero] at hnorm_eq
  exact hy0 (norm_eq_zero.mp hnorm_eq.symm)

private lemma localLog_ne_zero_of_infinite_order
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (v : PlaceAbove K p)
    (u : (𝓞 K)ˣ) (hinf : ∀ n : ℕ, 0 < n → u ^ n ≠ 1) :
    localLog v.val u ≠ 0 := by
  classical
  have : CharZero (v.val.adicCompletion K) := charZero_adicCompletion K v.val
  have hp : p.Prime := Fact.out
  have : Finite (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K)) :=
    finite_residueField_adicCompletionIntegers K v.val
  let : Fintype (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K)) :=
    Fintype.ofFinite _
  let q := Nat.card (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))
  have hq2 : 2 ≤ q := by
    have hcard : q = Fintype.card (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K)) :=
      Nat.card_eq_fintype_card
    rw [hcard]
    exact Fintype.one_lt_card
  have hqm1_pos : 0 < q - 1 := by omega
  let x : v.val.adicCompletion K := algebraMap K (v.val.adicCompletion K) ((↑u : 𝓞 K) : K)
  let z : v.val.adicCompletion K := x ^ (q - 1) - 1
  have hx_mem : x ∈ v.val.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact val_le_one_of_norm_le_one K v.val (FinitePlace.norm_le_one (v := v.val) K (u : 𝓞 K))
  have hx_unit_res : IsLocalRing.residue (v.val.adicCompletionIntegers K) ⟨x, hx_mem⟩ ≠ 0 := by
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff] at h0
    unfold HeightOneSpectrum.adicCompletionIntegers at h0
    rw [Valuation.mem_maximalIdeal_iff] at h0
    have hu_not_mem : (u : 𝓞 K) ∉ v.val.asIdeal := fun hmem =>
      v.val.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit)
    have hnorm1 : ‖x‖ = 1 :=
      (FinitePlace.norm_eq_one_iff_notMem (v := v.val) K (u : 𝓞 K)).mpr hu_not_mem
    have hnorm_lt : ‖x‖ < 1 := norm_lt_one_of_val_lt_one K v.val h0
    linarith
  have hz_norm_lt1 : ‖z‖ < 1 := by
    let rx : (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ :=
      Units.mk0 (IsLocalRing.residue (v.val.adicCompletionIntegers K) ⟨x, hx_mem⟩) hx_unit_res
    have hpow1 : rx ^ (q - 1) = 1 := by
      have hcard : Fintype.card (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ = q - 1 := by
        rw [Fintype.card_units]
        dsimp [q]
        rw [Nat.card_eq_fintype_card]
      rw [← hcard]
      exact pow_card_eq_one
    have hres0 : IsLocalRing.residue (v.val.adicCompletionIntegers K)
        (⟨x, hx_mem⟩ ^ (q - 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, sub_eq_zero]
      exact congrArg Units.val hpow1
    rw [IsLocalRing.residue_eq_zero_iff] at hres0
    unfold HeightOneSpectrum.adicCompletionIntegers at hres0
    rw [Valuation.mem_maximalIdeal_iff] at hres0
    have hz_val : Valued.v z < 1 := by simpa [z] using hres0
    exact norm_lt_one_of_val_lt_one K v.val hz_val
  let y : ℕ → v.val.adicCompletion K := fun r => (1 + z) ^ (p ^ r) - 1
  have hy_rec : ∀ r, y (r + 1) = (1 + y r) ^ p - 1 := by
    intro r
    dsimp [y]
    have hcancel : 1 + ((1 + z) ^ p ^ r - 1) = (1 + z) ^ p ^ r := by ring
    rw [hcancel, ← pow_mul, pow_succ]
  have hy_step_norm : ∀ r, ‖y r‖ < 1 →
      ‖y (r + 1)‖ ≤ max (‖y r‖ ^ p) (‖(p : v.val.adicCompletion K)‖ * ‖y r‖) := by
    intro r hr
    rw [hy_rec r]
    have hexp : (1 + y r) ^ p - 1 =
        (y r) ^ p + ∑ j ∈ Finset.Ico 1 p, (p.choose j : v.val.adicCompletion K) * (y r) ^ j := by
      have hb := add_pow (y r) 1 p
      rw [add_comm (y r) 1] at hb
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have hsplit1 :
          ∑ m ∈ Finset.range (p + 1), (y r) ^ m * 1 ^ (p - m) * (p.choose m : v.val.adicCompletion K) =
            (∑ m ∈ Finset.range p, (y r) ^ m * (p.choose m : v.val.adicCompletion K)) + (y r) ^ p := by
        rw [Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
      have hsplit2 :
          ∑ m ∈ Finset.range p, (y r) ^ m * (p.choose m : v.val.adicCompletion K) =
            1 + ∑ j ∈ Finset.Ico 1 p, (p.choose j : v.val.adicCompletion K) * (y r) ^ j := by
        have hrp : Finset.range p = insert 0 (Finset.Ico 1 p) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have := hp.pos; omega
        rw [hrp, Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hb, hsplit1, hsplit2]
      ring
    rw [hexp]
    refine le_trans (isNonarchimedean_norm_adicCompletion K v.val _ _) (max_le ?_ ?_)
    · rw [norm_pow]; exact le_max_left _ _
    · refine le_trans (norm_finset_sum_le K v.val _ _
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun j hj => ?_) (le_max_right _ _)
      rw [Finset.mem_Ico] at hj
      obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hj.2
      have hch : ‖(p.choose j : v.val.adicCompletion K)‖ ≤ ‖(p : v.val.adicCompletion K)‖ := by
        have hcast : (p.choose j : v.val.adicCompletion K) =
            (p : v.val.adicCompletion K) * (c : v.val.adicCompletion K) := by exact_mod_cast hc
        rw [hcast, norm_mul]
        have hc1 := norm_nat_adicCompletion_le_one K v.val c
        exact le_trans (mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)) (by linarith)
      have hpow : ‖y r‖ ^ j ≤ ‖y r‖ := by
        calc ‖y r‖ ^ j ≤ ‖y r‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hr.le hj.1
          _ = ‖y r‖ := pow_one _
      rw [norm_mul, norm_pow]
      exact mul_le_mul hch hpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  let ρ : ℝ := max ‖z‖ ‖(p : v.val.adicCompletion K)‖
  have hρ_lt1 : ρ < 1 := max_lt hz_norm_lt1 (norm_prime_lt_one K p v)
  have hρ_nn : 0 ≤ ρ := le_trans (norm_nonneg z) (le_max_left _ _)
  have hy_bound : ∀ r : ℕ, ‖y r‖ ≤ ρ ^ (r + 1) := by
    intro r
    induction r with
    | zero =>
      simp only [y, pow_zero, pow_one, add_sub_cancel_left, zero_add]
      exact le_max_left _ _
    | succ r ih =>
      have hyr_lt1 : ‖y r‖ < 1 := lt_of_le_of_lt ih (pow_lt_one₀ hρ_nn hρ_lt1 (Nat.succ_ne_zero r))
      refine le_trans (hy_step_norm r hyr_lt1) (max_le ?_ ?_)
      · calc
          ‖y r‖ ^ p ≤ ‖y r‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hyr_lt1.le hp.two_le
          _ ≤ (ρ ^ (r + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ih 2
          _ = ρ ^ (2 * (r + 1)) := by rw [← pow_mul, mul_comm]
          _ ≤ ρ ^ (r + 2) := pow_le_pow_of_le_one hρ_nn hρ_lt1.le (by omega)
      · calc
          ‖(p : v.val.adicCompletion K)‖ * ‖y r‖ ≤ ρ * ρ ^ (r + 1) :=
            mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hρ_nn
          _ = ρ ^ (r + 2) := by rw [← pow_succ']
  have hy_lt1 : ∀ r : ℕ, ‖y r‖ < 1 := fun r =>
    lt_of_le_of_lt (hy_bound r) (pow_lt_one₀ hρ_nn hρ_lt1 (Nat.succ_ne_zero r))
  have hlog_iter : ∀ r : ℕ,
      (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * (y r) ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) =
        (p : v.val.adicCompletion K) ^ r *
          (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * z ^ (k + 1) /
            ((k + 1 : ℕ) : v.val.adicCompletion K)) := by
    intro r
    induction r with
    | zero => simp [y]
    | succ r ih =>
      rw [hy_rec r, logSeries_pow_prime K p v (y r) (hy_lt1 r), ih, pow_succ']
      ring
  have htend_ρ : Filter.Tendsto (fun r : ℕ => ρ ^ (r + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨r, hr⟩ := (htend_ρ.eventually (gt_mem_nhds (norm_prime_pos K p v))).exists
  have hyr_lt_p : ‖y r‖ < ‖(p : v.val.adicCompletion K)‖ := lt_of_le_of_lt (hy_bound r) hr
  have hyr_ne0 : y r ≠ 0 := by
    intro h0
    have hpow : x ^ ((q - 1) * p ^ r) = 1 := by
      dsimp [y, z] at h0
      have hcancel : 1 + (x ^ (q - 1) - 1) = x ^ (q - 1) := by ring
      rw [hcancel, ← pow_mul] at h0
      exact sub_eq_zero.mp h0
    have hu_eq : (u ^ ((q - 1) * p ^ r) : 𝓞 K) = 1 := by
      apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
      apply (RingHom.injective (algebraMap K (v.val.adicCompletion K)))
      simpa [x] using hpow
    exact hinf ((q - 1) * p ^ r) (Nat.mul_pos hqm1_pos (pow_pos hp.pos r)) (Units.ext hu_eq)
  have hne := logSeries_ne_zero_of_norm_lt_prime K p v (y r) hyr_ne0 hyr_lt_p
  rw [hlog_iter r] at hne
  have hz_log_ne0 :
      (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * z ^ (k + 1) /
          ((k + 1 : ℕ) : v.val.adicCompletion K)) ≠ 0 :=
    fun h0 => hne (by rw [h0, mul_zero])
  change ((q - 1 : ℕ) : v.val.adicCompletion K)⁻¹ *
      (∑' k : ℕ, (-1 : v.val.adicCompletion K) ^ k * z ^ (k + 1) /
        ((k + 1 : ℕ) : v.val.adicCompletion K)) ≠ 0
  have hqm1_ne0 : ((q - 1 : ℕ) : v.val.adicCompletion K)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hqm1_pos.ne')
  exact mul_ne_zero hqm1_ne0 hz_log_ne0

private lemma leopoldt_rank_one
    (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K)
    (u : Fin 1 → (𝓞 K)ˣ)
    (hu : ∀ a : Fin 1 → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0)
    (b : Fin 1 → ℚ_[p])
    (hb : ∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0) :
    ∀ i, b i = 0 := by
  obtain ⟨v⟩ := exists_placeAbove K p
  have hinf : ∀ n : ℕ, 0 < n → (u 0) ^ n ≠ 1 := by
    intro n hn h1
    have ha0 := hu (fun _ => (n : ℤ)) (by simpa [zpow_natCast] using h1) 0
    omega
  have hlog : localLog v.val (u 0) ≠ 0 := localLog_ne_zero_of_infinite_order K p v (u 0) hinf
  have h0 : scalar v (b 0) * localLog v.val (u 0) = 0 := by simpa using hb v
  have hsb : scalar v (b 0) = 0 := (mul_eq_zero.mp h0).resolve_right hlog
  have hb0 : b 0 = 0 := RingHom.injective (scalar v) (by rw [hsb, map_zero])
  intro i
  fin_cases i
  exact hb0

private lemma prod_zpow_commGroup {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (f : ι → G) (k : ℤ) :
    (∏ i ∈ s, f i) ^ k = ∏ i ∈ s, f i ^ k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]

private lemma prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (x : G) (f : ι → ℤ) :
    (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

private lemma indep_units_card_le_rank
    (K : Type) [Field K] [NumberField K] (m : ℕ) (u : Fin m → (𝓞 K)ˣ)
    (hu : ∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) :
    m ≤ NumberField.Units.rank K := by
  let e : Fin m → (Fin (NumberField.Units.rank K) → ℤ) :=
    fun i => (NumberField.Units.exist_unique_eq_mul_prod K (u i)).choose.2
  let ζ : Fin m → NumberField.Units.torsion K :=
    fun i => (NumberField.Units.exist_unique_eq_mul_prod K (u i)).choose.1
  have hu_eq : ∀ i, u i = (ζ i : (𝓞 K)ˣ) * ∏ j, NumberField.Units.fundSystem K j ^ e i j :=
    fun i => (NumberField.Units.exist_unique_eq_mul_prod K (u i)).choose_spec.1
  have hζ_fin : ∀ i, IsOfFinOrder (ζ i : (𝓞 K)ˣ) := fun i => (ζ i).2
  let T : ℕ := ∏ i : Fin m, orderOf (ζ i : (𝓞 K)ˣ)
  have hT_pos : 0 < T := Finset.prod_pos fun i _ => (hζ_fin i).orderOf_pos
  have hlin_int : LinearIndependent ℤ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hprod_eq : (∏ i : Fin m, u i ^ ((T : ℤ) * g i)) = 1 := by
      have h1 : ∀ i, u i ^ ((T : ℤ) * g i) =
          ∏ j, NumberField.Units.fundSystem K j ^ ((T : ℤ) * g i * e i j) := by
        intro i
        rw [hu_eq i, mul_zpow, zpow_mul, zpow_natCast]
        have hdvd : orderOf (ζ i : (𝓞 K)ˣ) ∣ T :=
          Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hζ : (ζ i : (𝓞 K)ˣ) ^ T = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
        rw [hζ, one_zpow, one_mul, prod_zpow_commGroup]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm (e i j)]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [prod_zpow_eq_zpow_sum]
      have hsum : ∑ i : Fin m, (T : ℤ) * g i * e i j = 0 := by
        have hgj : (∑ i : Fin m, g i • e i) j = 0 := congrFun hg j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgj
        calc
          ∑ i : Fin m, (T : ℤ) * g i * e i j
              = (T : ℤ) * ∑ i : Fin m, g i * e i j := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (T : ℤ) * 0 := by rw [hgj]
          _ = 0 := mul_zero _
      rw [hsum, zpow_zero]
    intro i
    have hTi := hu (fun k => (T : ℤ) * g k) hprod_eq i
    exact (mul_eq_zero.mp hTi).resolve_left (Int.natCast_ne_zero.mpr hT_pos.ne')
  have hlin_rat : LinearIndependent ℚ (fun i j => (e i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ i : Fin m, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
    let g : Fin m → ℤ := fun i => (c i).num * ((D / (c i).den : ℕ) : ℤ)
    have hgc : ∀ i, (g i : ℚ) = (D : ℚ) * c i := by
      intro i
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      dsimp [g]
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).pos.ne'
      have hD_eq : ((D / (c i).den : ℕ) : ℚ) = (D : ℚ) / ((c i).den : ℚ) :=
        Nat.cast_div hdvd hden_ne
      have hc_eq : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := (Rat.num_div_den (c i)).symm
      change (((c i).num * ((D / (c i).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * c i
      rw [Int.cast_mul, Int.cast_natCast, hD_eq]
      conv_rhs => rw [hc_eq]
      ring
    have hg0 : ∑ i : Fin m, g i • e i = 0 := by
      funext j
      have hj : (∑ i : Fin m, c i * (e i j : ℚ)) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j
      have hq : ((∑ i : Fin m, g i * e i j : ℤ) : ℚ) = 0 := by
        push_cast
        calc
          ∑ i : Fin m, (g i : ℚ) * (e i j : ℚ)
              = ∑ i : Fin m, (D : ℚ) * c i * (e i j : ℚ) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [hgc i]
          _ = (D : ℚ) * ∑ i : Fin m, c i * (e i j : ℚ) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hj, mul_zero]
      have hi : ∑ i : Fin m, g i * e i j = 0 := by exact_mod_cast hq
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    intro i
    have hgi : g i = 0 := (Fintype.linearIndependent_iff.mp hlin_int) g hg0 i
    have hDc : (D : ℚ) * c i = 0 := by rw [← hgc i, hgi]; simp
    exact (mul_eq_zero.mp hDc).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hle := hlin_rat.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-- Two-unit (two-logarithm) abelian Leopoldt conjecture: for every abelian Galois number field
of Dirichlet unit rank at least 2, two ℤ-independent global units have ℚ_p-linearly independent
p-adic logarithm vectors across the places above p. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 ≤ NumberField.Units.rank K →
    (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime]
      (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K),
      (∀ v, Continuous (scalar v)) →
      (∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
        Continuous s' → s' = scalar v) →
      ∀ u : Fin 2 → (𝓞 K)ˣ,
        (∀ a : Fin 2 → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) →
        ∀ b : Fin 2 → ℚ_[p],
          (∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0) →
          ∀ i, b i = 0

/-- Higher-rank abelian Leopoldt conjecture: for every abelian Galois number field and every
m with 3 ≤ m ≤ Units.rank K, any m ℤ-independent global units have ℚ_p-linearly independent
p-adic logarithm vectors across the places above p. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (IsGalois ℚ K ∧ ∀ σ τ : K ≃ₐ[ℚ] K, σ * τ = τ * σ) →
    ∀ (p : ℕ) [Fact p.Prime]
      (scalar : (v : PlaceAbove K p) → ℚ_[p] →+* v.val.adicCompletion K),
      (∀ v, Continuous (scalar v)) →
      (∀ (v : PlaceAbove K p) (s' : ℚ_[p] →+* v.val.adicCompletion K),
        Continuous s' → s' = scalar v) →
      ∀ (m : ℕ), 3 ≤ m → m ≤ NumberField.Units.rank K →
        ∀ u : Fin m → (𝓞 K)ˣ,
          (∀ a : Fin m → ℤ, (∏ i, u i ^ a i) = 1 → ∀ i, a i = 0) →
          ∀ b : Fin m → ℚ_[p],
            (∀ v, ∑ i, scalar v (b i) * localLog v.val (u i) = 0) →
            ∀ i, b i = 0

theorem main : H1 → H2 → OMA.R_wp_leopoldt_s_conjecture_R1.H1 := by
  intro h1 h2 K _ _ _ hab p _ scalar hcont huniq m hm1 u hu b hb
  have hmr : m ≤ NumberField.Units.rank K := indep_units_card_le_rank K m u hu
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    exact leopoldt_rank_one K p scalar u hu b hb
  · by_cases hm_eq2 : m = 2
    · subst hm_eq2
      exact h1 K hmr hab p scalar hcont huniq u hu b hb
    · have hm3 : 3 ≤ m := by omega
      exact h2 K hab p scalar hcont huniq m hm3 hmr u hu b hb

end OMA.R_wp_leopoldt_s_conjecture_R1_H1_R1
