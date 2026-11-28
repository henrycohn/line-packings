module

public import LinePackings.Census.EightCatalogue

/-! # The signed and oriented catalogue match in arbitrary order -/

@[expose] public section

namespace LinePackings.Census

structure CatalogueRotation (N : ℕ) where
  key : String
  order : ℕ
  edges : List SignedEdge
  faces : List (List (Fin (2 * N)))

def CatalogueRotation.pattern {N : ℕ} (entry : CatalogueRotation N) (i j : Fin N) : Option Bool :=
  (entry.edges.find? (fun e => orderedPair e.first e.second == orderedPair i.val j.val)).map
    SignedEdge.negative

structure RotationWitness (N : ℕ) where
  which : ℕ
  permutation : Equiv.Perm (Fin N)
  switches : Fin N → Bool
  reverse : Bool

def RotationWitness.mappedFaces {N : ℕ} (w : RotationWitness N) (entry : CatalogueRotation N) :
    List (List ℕ) :=
  entry.faces.map (fun word =>
    let mapped := word.map (fun v =>
      let i : Fin N := ⟨v.val / 2, by have := v.isLt; omega⟩
      2 * (w.permutation i).val + ((decide (v.val % 2 = 1)).xor (w.switches i)).toNat)
    if w.reverse then mapped.reverse else mapped)

/-- The witness relabels all lines, preserving the represented support,
every signed contact and noncontact, and both oriented lifts of each face. -/
def RotationWitness.Matches {N : ℕ} (w : RotationWitness N) (entry : CatalogueRotation N)
    (cycle : ℕ) (state : RawState) : Prop :=
  state.nextVertex - cycle = entry.order ∧
  (∀ i : Fin N, (w.permutation i).val < state.nextVertex - cycle ↔ i.val < entry.order) ∧
  SignedGraphMatches state entry.pattern w.permutation w.switches ∧
  ((rawLiftedFaces cycle state).map startAtLeast).Perm ((w.mappedFaces entry).map startAtLeast)

instance {N : ℕ} (w : RotationWitness N) (entry : CatalogueRotation N) (cycle : ℕ) (state : RawState) :
    Decidable (w.Matches entry cycle state) := by
  unfold RotationWitness.Matches
  infer_instance

def EightCatalogueCase.rotation (e : EightCatalogueCase) : CatalogueRotation 8 :=
  ⟨e.key, e.order, e.edges, e.faces⟩

def EightCatalogueWitness.rotation (w : EightCatalogueWitness) : RotationWitness 8 :=
  ⟨w.which, w.permutation, w.switches, w.reverse⟩

theorem RotationWitness.Matches.exists_raw_face {N : ℕ} {w : RotationWitness N}
    {entry : CatalogueRotation N} {cycle : ℕ} {state : RawState} (h : w.Matches entry cycle state)
    {face : List ℕ} (hface : face ∈ w.mappedFaces entry) :
    ∃ raw ∈ rawLiftedFaces cycle state, List.IsRotated face raw := by
  have rotate (l : List ℕ) : l.IsRotated (startAtLeast l) := by
    unfold startAtLeast
    split
    · exact List.IsRotated.refl _
    · exact ⟨_,rfl⟩
  have hm := h.2.2.2.mem_iff.mpr (List.mem_map.mpr ⟨face,hface,rfl⟩)
  obtain ⟨raw,hr,he⟩ := List.mem_map.mp hm
  refine ⟨raw,hr,(rotate face).trans ?_⟩
  rw [← he]
  exact (rotate raw).symm

theorem eight_matches_iff_rotation {w : EightCatalogueWitness} {entry : EightCatalogueCase}
    {cycle : ℕ} {state : RawState} :
    w.Matches entry cycle state ↔
      (⟨w.which, w.permutation, w.switches, w.reverse⟩ : RotationWitness 8).Matches
        ⟨entry.key, entry.order, entry.edges, entry.faces⟩ cycle state :=
  Iff.rfl

/-- Look up a proposed relabelling and check it on the actual terminal state. -/
def acceptsRotation {N : ℕ} (catalogue : Array (CatalogueRotation N))
    (proposals : List (List (List ℕ) × RotationWitness N)) (cycle : ℕ) (state : RawState) : Bool :=
  match proposals.find? (fun p => p.1 == state.faces) with
  | none => false
  | some p => match catalogue[p.2.which]? with
    | none => false
    | some entry => decide (p.2.Matches entry cycle state)

theorem match_of_acceptsRotation {N : ℕ} {catalogue : Array (CatalogueRotation N)}
    {proposals : List (List (List ℕ) × RotationWitness N)} {cycle : ℕ} {state : RawState}
    (h : acceptsRotation catalogue proposals cycle state = true) :
    ∃ w : RotationWitness N, ∃ entry : CatalogueRotation N,
      catalogue[w.which]? = some entry ∧ w.Matches entry cycle state := by
  unfold acceptsRotation at h
  cases hp : proposals.find? (fun p => p.1 == state.faces) with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some p =>
    cases he : catalogue[p.2.which]? with
    | none => simp only [hp, he, Bool.false_eq_true] at h
    | some entry =>
      exact ⟨p.2, entry, he, of_decide_eq_true (by simpa only [hp, he] using h)⟩

/-- Pair the marked histories with their relabellings. The lengths agree
before the pair list is used. -/
def acceptsMarkedRotation {N : ℕ} (catalogue : Array (CatalogueRotation N)) (root : RawState)
    (histories : List (List (List ℕ))) (witnesses : List (RotationWitness N))
    (cycle : ℕ) (state : RawState) : Bool :=
  histories.length == witnesses.length &&
    acceptsRotation catalogue ((histories.map (root.faces ++ ·)).zip witnesses) cycle state

theorem match_of_acceptsMarkedRotation {N : ℕ} {catalogue : Array (CatalogueRotation N)}
    {root state : RawState} {histories : List (List (List ℕ))} {witnesses : List (RotationWitness N)}
    {cycle : ℕ} (h : acceptsMarkedRotation catalogue root histories witnesses cycle state = true) :
    ∃ w : RotationWitness N, ∃ entry : CatalogueRotation N,
      catalogue[w.which]? = some entry ∧ w.Matches entry cycle state :=
  match_of_acceptsRotation ((Bool.and_eq_true_iff.mp h).2)

end LinePackings.Census
