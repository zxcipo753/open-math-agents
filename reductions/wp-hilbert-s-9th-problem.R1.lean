import OMAStatements.S_wp_hilbert_s_9th_problem

/-! Separate the archimedean norm calculation from finite reciprocity.
Only real places with two negative arguments can contribute a sign.
At finite places skew symmetry supplies the second multiplicativity law. -/

namespace OMA.R_wp_hilbert_s_9th_problem_R1
open NumberField IsDedekindDomain OMA.S_wp_hilbert_s_9th_problem
open scoped Classical
noncomputable section

def H1 : Prop :=
  ∀ (p n : ℕ), p.Prime → 0 < n →
    ∀ (K : Type) [Field K] [NumberField K],
      (∃ ζ : K, IsPrimitiveRoot ζ (p ^ n)) →
      let negAt (w : InfinitePlace K) (a : Kˣ) : Prop :=
        ∃ h : w.IsReal, InfinitePlace.embedding_of_isReal h (a : K) < 0
      let signAt (k : ℕ) (w : InfinitePlace K) (a b : Kˣ) : rootsOfUnity k K :=
        if h : Even k ∧ negAt w a ∧ negAt w b then
          ⟨-1, (mem_rootsOfUnity k _).mpr h.1.neg_one_pow⟩
        else 1
      ∃ sf : HeightOneSpectrum (𝓞 K) → Kˣ → Kˣ → rootsOfUnity (p ^ n) K,
        (∀ v a a' b, sf v (a * a') b = sf v a b * sf v a' b) ∧
        (∀ v a b, sf v a b = (sf v b a)⁻¹) ∧
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ), sf v a b = 1 ↔
          IsNormFrom (v.adicCompletion K) (p ^ n)
            (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)) ∧
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a π : Kˣ), (p : 𝓞 K) ∉ v.asIdeal →
          v.valuation K a = 1 →
          v.valuation K π = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
          v.valuation K (((sf v a π : Kˣ) : K) -
            (a : K) ^ ((Ideal.absNorm v.asIdeal - 1) / p ^ n)) < 1) ∧
        (∀ a b : Kˣ, (Function.mulSupport fun v => sf v a b).Finite ∧
          (∏ᶠ v, sf v a b) * (∏ w, signAt (p ^ n) w a b) = 1)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k : ℕ), 0 < k →
    ∀ (w : InfinitePlace K) (a b : Kˣ),
      IsNormFrom w.Completion k (algebraMap K w.Completion a) (algebraMap K w.Completion b) ↔
        ¬ (Even k ∧ (∃ h : w.IsReal, InfinitePlace.embedding_of_isReal h (a : K) < 0) ∧
          (∃ h : w.IsReal, InfinitePlace.embedding_of_isReal h (b : K) < 0))

theorem main : H1 → H2 → type_of% @OMA.S_wp_hilbert_s_9th_problem.main := by
  intro hf hi p n hp hn K _ _ hζ
  let negAt (w : InfinitePlace K) (a : Kˣ) : Prop :=
    ∃ h : w.IsReal, InfinitePlace.embedding_of_isReal h (a : K) < 0
  let signAt (k : ℕ) (w : InfinitePlace K) (a b : Kˣ) : rootsOfUnity k K :=
    if h : Even k ∧ negAt w a ∧ negAt w b then
      ⟨-1, (mem_rootsOfUnity k _).mpr h.1.neg_one_pow⟩
    else 1
  have neg_mul (w : InfinitePlace K) (a b : Kˣ) :
      negAt w (a * b) ↔ (negAt w a ∧ ¬negAt w b) ∨ (¬negAt w a ∧ negAt w b) := by
    by_cases hw : w.IsReal
    · let f := InfinitePlace.embedding_of_isReal hw
      have hn (x : Kˣ) : f (x : K) ≠ 0 := (map_ne_zero f).mpr x.ne_zero
      have he (x : Kˣ) : negAt w x ↔ f (x : K) < 0 :=
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨hw, h⟩⟩
      rw [he, he, he, Units.val_mul, map_mul, mul_neg_iff]
      rcases lt_or_gt_of_ne (hn a) with ha | ha <;>
        rcases lt_or_gt_of_ne (hn b) with hb | hb <;> simp [ha, hb, ha.not_gt, hb.not_gt]
    · simp [negAt, hw]

  have sign_mul (k : ℕ) (w : InfinitePlace K) (a c b : Kˣ) :
      signAt k w (a*c) b = signAt k w a b * signAt k w c b := by
    apply Subtype.ext
    apply Units.ext
    by_cases hk : Even k <;> by_cases hb : negAt w b <;>
      by_cases ha : negAt w a <;> by_cases hc : negAt w c <;>
      simp [signAt, neg_mul, hk, hb, ha, hc]

  have symm_sign (k : ℕ) (w : InfinitePlace K) (a b : Kˣ) :
      signAt k w a b = signAt k w b a := by
    unfold signAt
    split_ifs <;> first | rfl | tauto
  obtain ⟨s, hm, hs, hnrm, ht, hr⟩ := hf p n hp hn K hζ
  refine ⟨s, signAt (p^n), hm, ?_, sign_mul _, ?_, hnrm, ?_, ht, hr⟩
  · intro v a b c
    rw [hs v a (b*c), hm, mul_inv, ← hs v a b, ← hs v a c]
  · intro w a b c
    rw [symm_sign _ w a (b*c), sign_mul, symm_sign _ w b a, symm_sign _ w c a]
  · intro w a b
    rw [hi K _ (pow_pos hp.pos n) w a b]
    change signAt (p^n) w a b = 1 ↔ ¬ (Even (p^n) ∧ negAt w a ∧ negAt w b)
    unfold signAt
    split
    · next h =>
        refine iff_of_false (fun e => ?_) (not_not.mpr h)
        have he : (-1 : K) = 1 := congrArg (fun z : rootsOfUnity (p^n) K => ((z : Kˣ) : K)) e
        norm_num at he
    · next h => exact iff_of_true rfl h

end
end OMA.R_wp_hilbert_s_9th_problem_R1
