import OMAStatements.S_opg_finding_k_edge_outerplanar_graph_embeddings

namespace OMA.R_opg_finding_k_edge_outerplanar_graph_embeddings_R1

open OMA.S_opg_finding_k_edge_outerplanar_graph_embeddings

/-- Hypothesis 1 (Polynomial-time minimum edge-outerplanarity index computation): there exists a
polynomial-time TM2 algorithm computing, for every graph input, the pair consisting of the input
and the exact minimum peeling round k over all plane layouts of that graph. -/
def H1 : Prop :=
  ∃ f : GraphInput → GraphInput × ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraph
      (fun p : GraphInput × ℕ => encodeGraph p.1 ++ encodeNatField p.2) f) ∧
    ∀ input : GraphInput, (f input).1 = input ∧
      ((∃ (rotation : Equiv.Perm input.2.Dart) (outer : Set (Face rotation)),
        IsPlaneLayout rotation outer) →
        (∃ (rotation : Equiv.Perm input.2.Dart) (outer : Set (Face rotation)),
          IsPlaneLayout rotation outer ∧ PeelsWithin rotation outer (f input).2) ∧
        ∀ (rotation' : Equiv.Perm input.2.Dart) (outer' : Set (Face rotation')) (k' : ℕ),
          IsPlaneLayout rotation' outer' → PeelsWithin rotation' outer' k' → (f input).2 ≤ k')

/-- Hypothesis 2 (Polynomial-time fixed-k edge-outerplanar layout synthesis): there exists a
polynomial-time TM2 algorithm taking a graph input and a peeling bound k and outputting the layout
code of a k-edge-outerplanar plane layout whenever one exists. -/
def H2 : Prop :=
  ∃ g : GraphInput × ℕ → List ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : GraphInput × ℕ => encodeGraph p.1 ++ encodeNatField p.2)
      (fun output : List ℕ => output.flatMap encodeNatField) g) ∧
    ∀ (input : GraphInput) (k : ℕ),
      (∃ (rotation : Equiv.Perm input.2.Dart) (outer : Set (Face rotation)),
        IsPlaneLayout rotation outer ∧ PeelsWithin rotation outer k) →
      ∃ (rotation : Equiv.Perm input.2.Dart) (outer : Set (Face rotation)),
        IsPlaneLayout rotation outer ∧ PeelsWithin rotation outer k ∧
          g (input, k) = layoutCode rotation outer k

/-- Hypothesis 3 (Sequential composition of polynomial-time TM2 graph algorithms): the composition
of a polynomial-time TM2 map from graph encodings to graph-index pairs with a polynomial-time TM2
map from graph-index pairs to layout-code lists is polynomial-time TM2 computable. -/
def H3 : Prop :=
  ∀ (f : GraphInput → GraphInput × ℕ) (g : GraphInput × ℕ → List ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraph
      (fun p : GraphInput × ℕ => encodeGraph p.1 ++ encodeNatField p.2) f) →
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : GraphInput × ℕ => encodeGraph p.1 ++ encodeNatField p.2)
      (fun output : List ℕ => output.flatMap encodeNatField) g) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraph
      (fun output : List ℕ => output.flatMap encodeNatField) (g ∘ f))

lemma peelsWithin_mono {n : ℕ} {G : SimpleGraph (Fin n)}
    {rotation : Equiv.Perm G.Dart} {outer : Set (Face rotation)} {k k' : ℕ}
    (hk : k ≤ k') (h : PeelsWithin rotation outer k) :
    PeelsWithin rotation outer k' := by
  intro d
  rcases h d with ⟨f, hf, h1 | h2⟩
  · exact ⟨f, hf, Or.inl (lt_of_lt_of_le h1 (Nat.cast_le.mpr hk))⟩
  · exact ⟨f, hf, Or.inr (lt_of_lt_of_le h2 (Nat.cast_le.mpr hk))⟩

lemma peelsWithin_zero_of_isEmpty {n : ℕ} {G : SimpleGraph (Fin n)}
    [IsEmpty G.Dart] (rotation : Equiv.Perm G.Dart) (outer : Set (Face rotation)) :
    PeelsWithin rotation outer 0 :=
  fun d => IsEmpty.elim inferInstance d

lemma peelsWithin_one_of_outer_univ {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) :
    PeelsWithin rotation Set.univ 1 := by
  intro d
  refine ⟨faceOf rotation d, Set.mem_univ _, Or.inl ?_⟩
  simp

lemma isOptimalCode_of_min_peelsWithin (input : GraphInput) (k : ℕ) (output : List ℕ)
    (hmin : ∀ (rotation' : Equiv.Perm input.2.Dart) (outer' : Set (Face rotation')) (k' : ℕ),
      IsPlaneLayout rotation' outer' → PeelsWithin rotation' outer' k' → k ≤ k')
    (hwit : ∃ (rotation : Equiv.Perm input.2.Dart) (outer : Set (Face rotation)),
      IsPlaneLayout rotation outer ∧ PeelsWithin rotation outer k ∧
        output = layoutCode rotation outer k) :
    IsOptimalCode input output := by
  rcases hwit with ⟨rotation, outer, hplane, hpeels, hout⟩
  exact ⟨rotation, outer, k, hplane, hpeels, hmin, hout⟩

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_opg_finding_k_edge_outerplanar_graph_embeddings.main := by
  intro h1 h2 h3
  rcases h1 with ⟨f, hf_poly, hf_spec⟩
  rcases h2 with ⟨g, hg_poly, hg_spec⟩
  refine ⟨g ∘ f, h3 f g hf_poly hg_poly, ?_⟩
  intro input hplanar
  have hfi := hf_spec input
  have hmin := (hfi.2 hplanar).2
  have hex := (hfi.2 hplanar).1
  have hpair : f input = (input, (f input).2) := Prod.ext hfi.1 rfl
  have hwit := hg_spec input (f input).2 hex
  rw [Function.comp_apply, hpair]
  exact isOptimalCode_of_min_peelsWithin input (f input).2 (g (input, (f input).2)) hmin hwit

end OMA.R_opg_finding_k_edge_outerplanar_graph_embeddings_R1
