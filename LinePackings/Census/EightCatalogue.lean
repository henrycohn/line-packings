module

public import LinePackings.Census.SignedGraphMatches
public import LinePackings.Census.GluedFaceWords
public import Mathlib.Data.List.Rotate
import Mathlib.Data.List.MinMax

/-! # Leaf acceptance for the eight-line catalogue

A rejected corner weight or a checked catalogue match is required at every
terminal state. A catalogue match checks the entire signed matrix, the
represented support, and both lifts of every ordered face.
-/

@[expose] public section

namespace LinePackings.Census

def faceCornerWeight (faceLength : ℕ) : ℕ :=
  if faceLength = 3 then 2 else if faceLength = 4 then 4 else 5

def cornerWeight (cycle : ℕ) (state : RawState) (vertex : ℕ) : ℕ :=
  ((state.faces.filter (fun face => (face.map (quotient cycle)).contains vertex)).map
    (fun face => faceCornerWeight face.length)).sum

def failsCornerWeight (cycle : ℕ) (state : RawState) : Bool :=
  (List.range (state.nextVertex - cycle)).any (fun v => decide (cornerWeight cycle state v ≤ 10))

theorem exists_le_cornerWeight_of_fails {cycle : ℕ} {state : RawState}
    (h : failsCornerWeight cycle state = true) :
    ∃ v < state.nextVertex - cycle, cornerWeight cycle state v ≤ 10 := by
  obtain ⟨v,hv,hweight⟩ := List.any_eq_true.mp h
  exact ⟨v,List.mem_range.mp hv,of_decide_eq_true hweight⟩

/-- Case representatives and both sheets of their oriented face boundaries.
Each lifted face label stores `2 * vertex + sheet`. -/
structure EightCatalogueCase where
  key : String
  order : ℕ
  edges : List SignedEdge
  faces : List (List (Fin 16))

def EightCatalogueCase.pattern (entry : EightCatalogueCase) (i j : Fin 8) : Option Bool :=
  (entry.edges.find? (fun e => orderedPair e.first e.second == orderedPair i.val j.val)).map
    SignedEdge.negative

/-- A proposed map from the catalogue's labels to the names in a raw state. -/
structure EightCatalogueWitness where
  which : ℕ
  permutation : Equiv.Perm (Fin 8)
  switches : Fin 8 → Bool
  reverse : Bool

/-- Start an oriented face word at its least lifted label. -/
def startAtLeast (face : List ℕ) : List ℕ :=
  match face.min? with
  | none => face
  | some start => face.rotate (face.idxOf start)

private theorem startAtLeast_isRotated (face : List ℕ) : face.IsRotated (startAtLeast face) := by
  unfold startAtLeast
  split
  · exact List.IsRotated.refl _
  · exact ⟨_,rfl⟩

def rawLiftedFaces (cycle : ℕ) (state : RawState) : List (List ℕ) :=
  (gluedFaceWords cycle state.faces).map (List.map (fun v => 2 * v.1 + v.2.toNat))

def EightCatalogueWitness.mappedFaces (w : EightCatalogueWitness) (entry : EightCatalogueCase) :
    List (List ℕ) :=
  entry.faces.map (fun word =>
    let mapped := word.map (fun v =>
      let i : Fin 8 := ⟨v.val / 2, by have := v.isLt; omega⟩
      2 * (w.permutation i).val + ((decide (v.val % 2 = 1)).xor (w.switches i)).toNat)
    if w.reverse then mapped.reverse else mapped)

def EightCatalogueWitness.Matches (w : EightCatalogueWitness) (entry : EightCatalogueCase)
    (cycle : ℕ) (state : RawState) : Prop :=
  state.nextVertex - cycle = entry.order ∧
  (∀ i : Fin 8, (w.permutation i).val < state.nextVertex - cycle ↔ i.val < entry.order) ∧
  SignedGraphMatches state entry.pattern w.permutation w.switches ∧
  ((rawLiftedFaces cycle state).map startAtLeast).Perm ((w.mappedFaces entry).map startAtLeast)

instance (w : EightCatalogueWitness) (entry : EightCatalogueCase) (cycle : ℕ) (state : RawState) :
    Decidable (w.Matches entry cycle state) := by
  unfold EightCatalogueWitness.Matches
  infer_instance

theorem EightCatalogueWitness.Matches.exists_raw_face {w : EightCatalogueWitness}
    {entry : EightCatalogueCase} {cycle : ℕ} {state : RawState} (h : w.Matches entry cycle state)
    {face : List ℕ} (hface : face ∈ w.mappedFaces entry) :
    ∃ raw ∈ rawLiftedFaces cycle state, List.IsRotated face raw := by
  have hf : startAtLeast face ∈ (w.mappedFaces entry).map startAtLeast :=
    List.mem_map.mpr ⟨face,hface,rfl⟩
  have hmem := h.2.2.2.mem_iff.mpr hf
  obtain ⟨raw,hraw,heq⟩ := List.mem_map.mp hmem
  refine ⟨raw,hraw,(startAtLeast_isRotated face).trans ?_⟩
  rw [← heq]
  exact (startAtLeast_isRotated raw).symm

theorem EightCatalogueWitness.Matches.exists_catalogue_face {w : EightCatalogueWitness}
    {entry : EightCatalogueCase} {cycle : ℕ} {state : RawState} (h : w.Matches entry cycle state)
    {raw : List ℕ} (hraw : raw ∈ rawLiftedFaces cycle state) :
    ∃ face ∈ w.mappedFaces entry, List.IsRotated raw face := by
  have hr : startAtLeast raw ∈ (rawLiftedFaces cycle state).map startAtLeast :=
    List.mem_map.mpr ⟨raw,hraw,rfl⟩
  have hmem := h.2.2.2.mem_iff.mp hr
  obtain ⟨face,hface,heq⟩ := List.mem_map.mp hmem
  refine ⟨face,hface,(startAtLeast_isRotated raw).trans ?_⟩
  rw [← heq]
  exact (startAtLeast_isRotated face).symm

/-- File-local proposals are indexed by face history. The catalogue entry and
all labelled data are checked on the state after the lookup. -/
def acceptsEightCatalogueMatch (catalogue : Array EightCatalogueCase)
    (proposals : List (List (List ℕ) × EightCatalogueWitness)) (cycle : ℕ) (state : RawState) : Bool :=
  match proposals.find? (fun p => p.1 == state.faces) with
  | none => false
  | some p => match catalogue[p.2.which]? with
    | none => false
    | some entry => decide (p.2.Matches entry cycle state)

theorem match_of_acceptsEightCatalogueMatch {catalogue : Array EightCatalogueCase}
    {proposals : List (List (List ℕ) × EightCatalogueWitness)} {cycle : ℕ} {state : RawState}
    (h : acceptsEightCatalogueMatch catalogue proposals cycle state = true) :
    ∃ p ∈ proposals, ∃ entry : EightCatalogueCase,
      catalogue[p.2.which]? = some entry ∧ p.2.Matches entry cycle state := by
  unfold acceptsEightCatalogueMatch at h
  cases hp : proposals.find? (fun p => p.1 == state.faces) with
  | none => simp only [hp, Bool.false_eq_true] at h
  | some p =>
    cases he : catalogue[p.2.which]? with
    | none => simp only [hp, he, Bool.false_eq_true] at h
    | some entry =>
      exact ⟨p,List.mem_of_find?_eq_some hp,entry,he,
        of_decide_eq_true (by simpa only [hp, he] using h)⟩

def acceptsEightCatalogue (catalogue : Array EightCatalogueCase)
    (proposals : List (List (List ℕ) × EightCatalogueWitness)) (cycle : ℕ) (state : RawState) : Bool :=
  failsCornerWeight cycle state || acceptsEightCatalogueMatch catalogue proposals cycle state

theorem cornerWeight_or_match_of_acceptsEightCatalogue {catalogue : Array EightCatalogueCase}
    {proposals : List (List (List ℕ) × EightCatalogueWitness)} {cycle : ℕ} {state : RawState}
    (h : acceptsEightCatalogue catalogue proposals cycle state = true) :
    (∃ v < state.nextVertex - cycle, cornerWeight cycle state v ≤ 10) ∨
    ∃ (w : EightCatalogueWitness) (entry : EightCatalogueCase),
      catalogue[w.which]? = some entry ∧ w.Matches entry cycle state := by
  unfold acceptsEightCatalogue at h
  rcases Bool.or_eq_true_iff.mp h with hw | hm
  · exact Or.inl (exists_le_cornerWeight_of_fails hw)
  · obtain ⟨p,_,entry,he,hmatch⟩ := match_of_acceptsEightCatalogueMatch hm
    exact Or.inr ⟨p.2,entry,he,hmatch⟩

end LinePackings.Census
