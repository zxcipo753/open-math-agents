import OMAStatements.S_opg_algorithm_for_graph_homomorphisms

namespace OMA.R_opg_algorithm_for_graph_homomorphisms_R1

open OMA.S_opg_algorithm_for_graph_homomorphisms

/-- Hypothesis 1 (Small-target regime m <= n): there exists a multi-stack Turing machine deciding
graph homomorphism restricted to instances with |V(H)| <= |V(G)| in time O(c^(sqrt L)) in the
input encoding length L. -/
def H1 : Prop :=
  ∃ (C c : ℕ) (M : Turing.TM2ComputableInTime encode (fun b : Bool => [b])
      (fun x : Inst => if x.2.1 ≤ x.1 then hom x else false)),
    ∀ L : ℕ, M.time L ≤ C * c ^ Nat.sqrt L

/-- Hypothesis 2 (Large-target regime n < m): there exists a multi-stack Turing machine deciding
graph homomorphism restricted to instances with |V(G)| < |V(H)| in time O(c^(sqrt L)) in the
input encoding length L. -/
def H2 : Prop :=
  ∃ (C c : ℕ) (M : Turing.TM2ComputableInTime encode (fun b : Bool => [b])
      (fun x : Inst => if x.1 < x.2.1 then hom x else false)),
    ∀ L : ℕ, M.time L ≤ C * c ^ Nat.sqrt L

/-- Hypothesis 3 (Boolean disjunction simulation for TM2ComputableInTime): given two timed TM2
deciders on graph-homomorphism instances, their pointwise Boolean disjunction is computable by a
TM2 machine whose time bound is at most a constant multiple of the sum of their time bounds plus
linear input-copying overhead. -/
def H3 : Prop :=
  ∀ (f₁ f₂ : Inst → Bool)
    (M₁ : Turing.TM2ComputableInTime encode (fun b : Bool => [b]) f₁)
    (M₂ : Turing.TM2ComputableInTime encode (fun b : Bool => [b]) f₂),
    ∃ (K : ℕ) (M : Turing.TM2ComputableInTime encode (fun b : Bool => [b])
        (fun x : Inst => f₁ x || f₂ x)),
      ∀ L : ℕ, M.time L ≤ K * (M₁.time L + M₂.time L + L + 1)

lemma adjBits_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjBits G).length = n * n := by
  classical
  unfold adjBits
  rw [List.length_flatMap]
  have hmap :
      (List.finRange n).map
        (fun i => ((List.finRange n).map (fun j => decide (G.Adj i j))).length) =
      List.replicate n n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

lemma encode_length (x : Inst) :
    (encode x).length = x.1 * x.1 + x.2.1 * x.2.1 + x.1 + x.2.1 + 2 := by
  unfold encode
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    adjBits_length]
  omega

lemma sqrt_encode_length_le (x : Inst) :
    Nat.sqrt (encode x).length ≤ x.1 + x.2.1 + 2 := by
  have hsq : (encode x).length ≤ (x.1 + x.2.1 + 2) * (x.1 + x.2.1 + 2) := by
    rw [encode_length]
    nlinarith
  calc Nat.sqrt (encode x).length
      ≤ Nat.sqrt ((x.1 + x.2.1 + 2) * (x.1 + x.2.1 + 2)) := Nat.sqrt_le_sqrt hsq
    _ = x.1 + x.2.1 + 2 := Nat.sqrt_eq _

lemma quad_le_four_mul_two_pow (s : ℕ) :
    s * s + s + 2 ≤ 4 * 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 * k + 2 ≤ 4 * 2 ^ k := by
      clear ih
      induction k with
      | zero => norm_num
      | succ j ihj =>
        have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    nlinarith

lemma encode_length_le_four_mul_two_pow (x : Inst) :
    (encode x).length ≤ 4 * 2 ^ (x.1 + x.2.1) := by
  rw [encode_length]
  have h1 : x.1 * x.1 + x.2.1 * x.2.1 + x.1 + x.2.1 + 2 ≤
      (x.1 + x.2.1) * (x.1 + x.2.1) + (x.1 + x.2.1) + 2 := by
    nlinarith
  exact le_trans h1 (quad_le_four_mul_two_pow (x.1 + x.2.1))

lemma hom_eq_regime_or :
    (fun x : Inst =>
      (if x.2.1 ≤ x.1 then hom x else false) ||
      (if x.1 < x.2.1 then hom x else false)) = hom := by
  funext x
  by_cases h : x.2.1 ≤ x.1
  · have hlt : ¬ x.1 < x.2.1 := Nat.not_lt.mpr h
    simp [h, hlt]
  · have hlt : x.1 < x.2.1 := Nat.lt_of_not_ge h
    simp [h, hlt]

lemma tm2_time_cast {f g : Inst → Bool} (h : f = g)
    (M : Turing.TM2ComputableInTime encode (fun b : Bool => [b]) f) (L : ℕ) :
    (h ▸ M).time L = M.time L := by
  subst h
  rfl

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_algorithm_for_graph_homomorphisms.main := by
  intro h1 h2 h3
  rcases h1 with ⟨C₁, c₁, M₁, hM₁⟩
  rcases h2 with ⟨C₂, c₂, M₂, hM₂⟩
  obtain ⟨K, M_or, hM_or⟩ := h3 _ _ M₁ M₂
  let M : Turing.TM2ComputableInTime encode (fun b : Bool => [b]) hom :=
    hom_eq_regime_or ▸ M_or
  let c : ℕ := max 2 (max c₁ c₂)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc2' : c₂ ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc_pos : 1 ≤ c := le_trans (by norm_num) hc2
  refine ⟨K * ((C₁ + C₂) * c ^ 2 + 5), c, M, ?_⟩
  intro x
  have htime_eq : M.time (encode x).length = M_or.time (encode x).length :=
    tm2_time_cast hom_eq_regime_or M_or (encode x).length
  rw [htime_eq]
  set s := x.1 + x.2.1
  set L := (encode x).length
  have hsq : Nat.sqrt L ≤ s + 2 := sqrt_encode_length_le x
  have hL : L ≤ 4 * 2 ^ s := encode_length_le_four_mul_two_pow x
  have h2pow : 2 ^ s ≤ c ^ s := Nat.pow_le_pow_left hc2 s
  have h1pow : c₁ ^ Nat.sqrt L ≤ c ^ (s + 2) :=
    le_trans (Nat.pow_le_pow_left hc1 _) (Nat.pow_le_pow_right hc_pos hsq)
  have h2pow' : c₂ ^ Nat.sqrt L ≤ c ^ (s + 2) :=
    le_trans (Nat.pow_le_pow_left hc2' _) (Nat.pow_le_pow_right hc_pos hsq)
  have hm1 : M₁.time L ≤ C₁ * c ^ (s + 2) :=
    le_trans (hM₁ L) (Nat.mul_le_mul_left C₁ h1pow)
  have hm2 : M₂.time L ≤ C₂ * c ^ (s + 2) :=
    le_trans (hM₂ L) (Nat.mul_le_mul_left C₂ h2pow')
  have hpow_split : c ^ (s + 2) = c ^ 2 * c ^ s := by ring
  have hcs_ge1 : 1 ≤ c ^ s := Nat.one_le_pow s c hc_pos
  have hsum : M₁.time L + M₂.time L + L + 1 ≤ ((C₁ + C₂) * c ^ 2 + 5) * c ^ s := by
    rw [hpow_split] at hm1 hm2
    nlinarith
  calc
    M_or.time L ≤ K * (M₁.time L + M₂.time L + L + 1) := hM_or L
    _ ≤ K * (((C₁ + C₂) * c ^ 2 + 5) * c ^ s) := Nat.mul_le_mul_left K hsum
    _ = K * ((C₁ + C₂) * c ^ 2 + 5) * c ^ s := by ring

end OMA.R_opg_algorithm_for_graph_homomorphisms_R1
