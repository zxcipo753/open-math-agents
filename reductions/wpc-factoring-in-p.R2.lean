import OMAStatements.S_wpc_factoring_in_p

namespace OMA.R_wpc_factoring_in_p_R2

open OMA.S_wpc_factoring_in_p

private lemma two_adic_decomp {N : ℕ} (hN : 2 ≤ N) :
    let k := N.factorization 2
    let m := N / 2 ^ k
    2 ^ k * m = N ∧ Odd m ∧ 1 ≤ m := by
  have hN0 : N ≠ 0 := by omega
  have hdvd : 2 ^ N.factorization 2 ∣ N := Nat.ordProj_dvd N 2
  have hmul : 2 ^ N.factorization 2 * (N / 2 ^ N.factorization 2) = N := Nat.mul_div_cancel' hdvd
  have hnot2 : ¬ 2 ∣ N / 2 ^ N.factorization 2 := by
    intro h2
    have hpow : 2 ^ (N.factorization 2 + 1) ∣ N := by
      obtain ⟨t, ht⟩ := h2
      refine ⟨t, ?_⟩
      calc N = 2 ^ N.factorization 2 * (N / 2 ^ N.factorization 2) := hmul.symm
        _ = 2 ^ N.factorization 2 * (2 * t) := by rw [ht]
        _ = 2 ^ (N.factorization 2 + 1) * t := by ring
    have hle : N.factorization 2 + 1 ≤ N.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN0).mp hpow
    omega
  have hodd : Odd (N / 2 ^ N.factorization 2) := by
    rw [Nat.odd_iff]
    have hmod : (N / 2 ^ N.factorization 2) % 2 ≠ 0 := by
      intro h0
      exact hnot2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hmpos : 1 ≤ N / 2 ^ N.factorization 2 := by
    refine Nat.pos_of_ne_zero fun hm0 => ?_
    rw [hm0, mul_zero] at hmul
    omega
  exact ⟨hmul, hodd, hmpos⟩

private lemma isFactorizationOutput_of_two_adic {N : ℕ} (hN : 2 ≤ N)
    {g : List Bool → List Bool}
    (hg : ∀ m : ℕ, 3 ≤ m → Odd m → IsFactorizationOutput m (g (enc m))) :
    let k := N.factorization 2
    let m := N / 2 ^ k
    IsFactorizationOutput N
      ((List.replicate k 2).flatMap enc ++ (if m = 1 then [] else g (enc m))) := by
  intro k m
  obtain ⟨hmul, hodd, _hmpos⟩ := two_adic_decomp hN
  change 2 ^ k * m = N at hmul
  change Odd m at hodd
  by_cases hm1 : m = 1
  · simp only [hm1, ↓reduceIte, List.append_nil]
    refine ⟨List.replicate k 2, ?_, ?_, rfl⟩
    · intro p hp
      rw [List.mem_replicate] at hp
      rw [hp.2]
      exact Nat.prime_two
    · rw [List.prod_replicate, ← hmul, hm1, mul_one]
  · simp only [hm1, ↓reduceIte]
    have hm3 : 3 ≤ m := by
      rcases hodd with ⟨t, ht⟩
      omega
    obtain ⟨L, hLprime, hLprod, hLout⟩ := hg m hm3 hodd
    refine ⟨List.replicate k 2 ++ L, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp2 | hpL
      · rw [List.mem_replicate] at hp2
        rw [hp2.2]
        exact Nat.prime_two
      · exact hLprime p hpL
    · rw [List.prod_append, List.prod_replicate, hLprod, hmul]
    · rw [List.flatMap_append, hLout]

/-- Deterministic polynomial-time prime factorization for all odd integers `m ≥ 3`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g) ∧
    ∀ m : ℕ, 3 ≤ m → Odd m → IsFactorizationOutput m (g (enc m))

/-- Polynomial-time 2-adic preprocessing wrapper: given a polynomial-time algorithm `g`, there is a
polynomial-time algorithm `f` that strips the maximal power of `2` from `N` (`k = v_2(N)`,
`m = N / 2^k`), emits `k` encoded copies of `2`, and appends `g (enc m)` when `m > 1`. -/
def H2 : Prop :=
  ∀ g : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g) →
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (id : List Bool → List Bool) f) ∧
      ∀ N : ℕ, 2 ≤ N →
        let k := N.factorization 2
        let m := N / 2 ^ k
        f (enc N) = (List.replicate k 2).flatMap enc ++ (if m = 1 then [] else g (enc m))

theorem main : H1 → H2 → type_of% @OMA.S_wpc_factoring_in_p.main := by
  classical
  intro hOdd hWrap
  obtain ⟨g, hgpoly, hgspec⟩ := hOdd
  obtain ⟨f, hfpoly, hfspec⟩ := hWrap g hgpoly
  refine ⟨f, 0, hfpoly, ?_⟩
  intro N hN
  have hdet : IsFactorizationOutput N (f (enc N)) := by
    rw [hfspec N hN]
    exact isFactorizationOutput_of_two_adic hN hgspec
  have hzero : (0 : Polynomial ℕ).eval (enc N).length = 0 := Polynomial.eval_zero
  rw [hzero]
  have hfilt : (Finset.univ.filter (fun r : Fin 0 → Bool =>
      IsFactorizationOutput N (f (enc N ++ List.ofFn r)))) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hnil : List.ofFn r = [] := List.ofFn_zero
    rw [hnil, List.append_nil]
    exact hdet
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

end OMA.R_wpc_factoring_in_p_R2
