import OMAStatements.S_wp_quantum_pcp_conjecture

/-!
# From one round of gap amplification to a constant relative gap

Measure the gap per term. The input encoding pays at least one bit per
term, so normalizing costs at most one additional power of the input
length. A fixed schedule of doublings then works without testing a
ground energy. Linear growth of the encoding in one round yields a
polynomial bound for every intermediate string.

The three steps separate the local Hamiltonian construction from two
uniform machine tasks, bounded iteration and exact basis-state output.
-/

namespace OMA.R_wp_quantum_pcp_conjecture_R1

open OMA.S_wp_quantum_pcp_conjecture

/-- A single efficient transformation at fixed locality. It doubles the gap
per term up to a fixed ceiling and has linear growth in encoded length. -/
def H1 : Prop :=
  ∃ (k c : ℕ) (ε : ℚ) (F : Instance → Instance),
    5 ≤ k ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∃ (s l q B d : ℕ) (m : Compiler s l q), 0 < B ∧
      ∀ I : Instance, I.Valid k → (I.Yes ∨ I.No) →
        (F I).Valid k ∧ (I.Yes → (F I).Yes) ∧ (I.No → (F I).No) ∧
        (F I).encode.length + 1 ≤ 2^c * (I.encode.length + 1) ∧
        min ε (2 * ((I.upper - I.lower) / (I.terms.length : ℚ))) ≤
          ((F I).upper - (F I).lower) / ((F I).terms.length : ℚ) ∧
        ∃ t ≤ B * (I.encode.length + 1)^d,
          (compile m I.encode t).l = none ∧ (compile m I.encode t).stk 0 = (F I).encode

/-- Uniform iteration on encoded data. The number of rounds is the binary
length of a fixed power of the input size. A polynomial bound on all
intermediate encodings is supplied separately. -/
def H2 : Prop :=
  ∀ (X : Type) (enc : X → List Bool) (D : X → Prop) (F : X → X) (a : ℕ),
    (∀ x, D x → D (F x)) →
    (∃ (s l q B d : ℕ) (m : Compiler s l q), 0 < B ∧
      ∀ x, D x → ∃ t ≤ B * ((enc x).length + 1)^d,
        (compile m (enc x) t).l = none ∧ (compile m (enc x) t).stk 0 = enc (F x)) →
    (∃ C b : ℕ, ∀ x, D x → ∀ i ≤ Nat.log 2 (((enc x).length + 1)^a) + 1,
      (enc (F^[i] x)).length + 1 ≤ C * ((enc x).length + 1)^b) →
    ∃ (s l q B d : ℕ) (m : Compiler s l q), 0 < B ∧
      ∀ x, D x → ∃ t ≤ B * ((enc x).length + 1)^d,
        (compile m (enc x) t).l = none ∧ (compile m (enc x) t).stk 0 =
          enc (F^[Nat.log 2 (((enc x).length + 1)^a) + 1] x)

/-- Compile any polynomial-time string output into a circuit preparing
that string with certainty on a single basis vector. -/
def H3 : Prop :=
  ∀ (X : Type) (enc : X → List Bool) (D : X → Prop) (out : X → List Bool),
    (∃ (s l q B d : ℕ) (m : Compiler s l q), 0 < B ∧
      ∀ x, D x → ∃ t ≤ B * ((enc x).length + 1)^d,
        (compile m (enc x) t).l = none ∧ (compile m (enc x) t).stk 0 = out x) →
    ∃ (s l q B d : ℕ) (m : Compiler s l q), 0 < B ∧
      ∀ x, D x → ∃ (t : ℕ) (C : Circuit), C.Valid ∧ t ≤ B * ((enc x).length + 1)^d ∧
        (compile m (enc x) t).l = none ∧ (compile m (enc x) t).stk 0 = C.encode ∧
        ∃ i, C.outcome i = out x ∧ ‖C.final i‖ ^ 2 = 1

lemma termBound (I : Instance) : I.terms.length ≤ I.encode.length + 1 := by
  have h : ∀ ts : List LocalTerm, ts.length ≤ (ts.flatMap LocalTerm.encode).length := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht : 1 ≤ t.encode.length := by
        simp only [LocalTerm.encode, encodeList, encodeNat, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have := h I.terms
  simp only [Instance.encode, encodeList, List.length_append]
  omega

private lemma widthBound {n a c i : ℕ} (hn : 0 < n)
    (hi : i ≤ Nat.log 2 (n^a) + 1) :
    (2^c)^i * n ≤ 2^c * n^(a*c+1) := by
  have h : 2^i ≤ 2 * n^a := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ?_
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (pow_ne_zero _ hn.ne'))
  rw [← pow_mul, Nat.mul_comm c i, pow_mul, pow_succ, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right n (by simpa only [mul_pow] using Nat.pow_le_pow_left h c)

private lemma gapBound (I : Instance) (g : ℕ) (hI : 0 < I.terms.length)
    (hg : 1 / ((I.encode.length + 1 : ℕ) : ℚ)^g ≤ I.upper - I.lower) :
    1 ≤ (2 : ℚ)^(Nat.log 2 ((I.encode.length + 1)^(g+1)) + 1) *
      ((I.upper - I.lower) / (I.terms.length : ℚ)) := by
  let n := I.encode.length + 1
  have hn : 0 < (n : ℚ) := by unfold n; positivity
  have ht : 0 < (I.terms.length : ℚ) := by exact_mod_cast hI
  have hm : (I.terms.length : ℚ) ≤ n := by exact_mod_cast termBound I
  have hpow : (n : ℚ)^(g+1) ≤ (2 : ℚ)^(Nat.log 2 (n^(g+1)) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^(g+1))).le
  have hp : 1 ≤ (I.upper - I.lower) * (n : ℚ)^g :=
    (div_le_iff₀ (pow_pos hn g)).mp hg
  have hd : 0 ≤ I.upper - I.lower := le_trans (by positivity) hg
  rw [← mul_div_assoc, le_div_iff₀ ht, one_mul]
  calc
    _ ≤ (n : ℚ) := hm
    _ ≤ ((I.upper - I.lower) * (n : ℚ)^g) * n := le_mul_of_one_le_left hn.le hp
    _ = (n : ℚ)^(g+1) * (I.upper - I.lower) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow hd

private lemma successBound (C : Circuit) (P : List Bool → Prop) (i : Basis C.qubits)
    (hi : P (C.outcome i)) (he : ‖C.final i‖ ^ 2 = 1) : (2 / 3 : ℝ) ≤ C.success P := by
  classical
  unfold Circuit.success
  apply le_trans _ (Finset.single_le_sum (a := i) (fun j _ => ?_) (Finset.mem_univ i))
  · rw [if_pos hi, he]
    norm_num
  · split <;> positivity

private lemma cappedGrowth (ε : ℚ) (hε : 0 < ε) (u : ℕ → ℚ)
    (step : ∀ i, min ε (2 * u i) ≤ u (i+1)) (r : ℕ) :
    min ε (2^r * u 0) ≤ u r := by
  induction r with
  | zero => simp
  | succ i ih =>
    apply le_trans _ (step i)
    refine le_min (min_le_left _ _) ?_
    rcases le_total ε (2^i * u 0) with h | h
    · rw [min_eq_left h] at ih
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at ih
      rw [pow_succ', mul_assoc]
      exact (min_le_right _ _).trans (by linarith)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_quantum_pcp_conjecture.main := by
  intro amp loop emit
  obtain ⟨k, c, ε, F, hk, hε, hsmall, s, l, q, B, d, m, hB, step⟩ := amp
  refine ⟨k, ε, by omega, hε, ?_⟩
  intro g
  let D (I : Instance) := I.Valid k ∧ (I.Yes ∨ I.No)
  let gap (I : Instance) := (I.upper - I.lower) / (I.terms.length : ℚ)
  let r (I : Instance) := Nat.log 2 ((I.encode.length + 1)^(g+1)) + 1
  have closed : ∀ I, D I → D (F I) := by
    intro I h
    obtain ⟨hv, hy, hn, _⟩ := step I h.1 h.2
    exact ⟨hv, h.2.imp hy hn⟩
  have track (I : Instance) (h : D I) (i : ℕ) :
      D (F^[i] I) ∧ (I.Yes → (F^[i] I).Yes) ∧ (I.No → (F^[i] I).No) ∧
        (F^[i] I).encode.length + 1 ≤ (2^c)^i * (I.encode.length + 1) := by
    induction i with
    | zero => exact ⟨h, id, id, by simp⟩
    | succ i ih =>
      obtain ⟨hv, hy, hn, hw⟩ := ih
      obtain ⟨_, fy, fnn, fw, _⟩ := step _ hv.1 hv.2
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ⟨closed _ hv, fun a => fy (hy a), fun a => fnn (hn a),
        fw.trans (Nat.mul_le_mul_left _ hw)⟩
  have execute := loop Instance Instance.encode D F (g+1) closed
    ⟨s, l, q, B, d, m, hB, fun I h => (step I h.1 h.2).2.2.2.2.2⟩
    ⟨2^c, (g+1)*c+1, fun I h i hi =>
      (track I h i).2.2.2.trans (widthBound (Nat.succ_pos _) hi)⟩
  obtain ⟨s', l', q', B', d', m', hb, run⟩ :=
    emit Instance Instance.encode D (fun I => (F^[r I] I).encode) execute
  refine ⟨s', l', q', B', d', m', hb, ?_⟩
  intro I hv hg hp
  have h : D I := by
    refine ⟨⟨hv.1, hv.2.1, ?_⟩, hp⟩
    intro T ht
    obtain ⟨hn, hl, rest⟩ := hv.2.2 T ht
    exact ⟨hn, hl.trans hk, rest⟩
  obtain ⟨t, C, valid, time, halt, out, i, hi, he⟩ := run I h
  refine ⟨t, C, valid, time, halt, out, successBound C _ i ?_ he⟩
  obtain ⟨hJ, yes, no, _⟩ := track I h (r I)
  refine ⟨F^[r I] I, hJ.1, ?_, ⟨0, by simpa using hi⟩, yes, no⟩
  have grow : ∀ j, min ε (2 * gap (F^[j] I)) ≤ gap (F^[j+1] I) := by
    intro j
    have hj := (track I h j).1
    rw [Function.iterate_succ_apply']
    exact (step _ hj.1 hj.2).2.2.2.2.1
  have target : ε ≤ 2^(r I) * gap I := hsmall.trans (gapBound I g hv.1 hg)
  have hend := cappedGrowth ε hε (fun j => gap (F^[j] I)) grow (r I)
  change min ε (2^(r I) * gap I) ≤ gap (F^[r I] I) at hend
  rw [min_eq_left target] at hend
  exact (le_div_iff₀ (by exact_mod_cast hJ.1.1 : 0 < ((F^[r I] I).terms.length : ℚ))).mp hend

end OMA.R_wp_quantum_pcp_conjecture_R1
