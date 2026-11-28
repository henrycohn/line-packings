module

public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Geometry.Gram.RankThreeAngleReplay
public import LinePackings.Census.PackedRotationPatterns

/-! # Rank-three exclusions on individual signed rotations

Sector and triangle-fan inequalities narrow a Gram matrix before replay.
When the contraction chooses a determinant sign, the supplied face sides
are checked in one common orientation. Unsigned programs use both roots.
-/

@[expose] public section

namespace LinePackings.DirectSubgraphs
open Census Census.PackedDisk RankThreeGram

inductive OrientationData (N : ℕ) where
  | unsigned
  | signed (table : ℕ) (joins : List (RotationFaceJoin N))

def OrientationData.signs {N : ℕ} : OrientationData N → Signs N
  | .unsigned => fun _ _ _ => none
  | .signed table _ => encodedSigns table

def OrientationData.Valid {N : ℕ} (e : CatalogueRotation N) : OrientationData N → Prop
  | .unsigned => True
  | .signed table joins => e.checkFaceConnectivity joins = true ∧ SidesValid e table

instance {N : ℕ} (e : CatalogueRotation N) (o : OrientationData N) : Decidable (o.Valid e) := by
  cases o <;> unfold OrientationData.Valid <;> infer_instance

theorem OrientationData.correct {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hp : 0 < coherence s.packing.val)
    {o : OrientationData N} (h : o.Valid e) : CorrectSigns o.signs (s.inRotation w) := by
  cases o with
  | unsigned => exact fun _ _ _ _ => True.intro
  | signed t joins =>
    obtain ⟨b,hs⟩ := s.leaf.exists_rotation_face_sides hp s.stars hm h.1
    exact encoded_signs_correct hs h.2

structure FaceCase (N : ℕ) (bounds : ScaledIntervals.Bounds) (table : List ℕ) where
  index : ℕ
  code : RotationCode
  orientation : OrientationData N
  cuts : List (AngleCut N)
  tree : CoherenceTree N
  rotationVerified : checkRotation N (entry table index) (code.entry N) = true
  signsValid : orientation.Valid (code.entry N)
  cutsValid : ∀ a ∈ cuts, a.Valid (code.entry N)
  checked : tree.withAngles (PackedGram.pattern code.edges) orientation.signs cuts (fun _ _ => false) bounds = true

theorem FaceCase.darts {N bounds table} (c : FaceCase N bounds table) :
    PackedDartsAgree N (entry table c.index) (c.code.entry N) :=
  (checkRotation_sound c.rotationVerified).1

theorem FaceCase.faces {N bounds table} (c : FaceCase N bounds table) :
    LinePackings.Certificates.Map.FaceOrbits (entry table c.index) (c.code.entry N).dartFaces :=
  (checkRotation_sound c.rotationVerified).2

theorem FaceCase.impossible {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    {bounds : ScaledIntervals.Bounds} {table : List ℕ} (c : FaceCase N bounds table)
    (s : SelectedPeeling N cap r K) {w : RotationWitness N}
    (hm : w.Matches (c.code.entry N) s.walk.length s.leaf.state)
    (hp : 0 < coherence s.packing.val) (hI : Contains bounds (coherence s.packing.val)) : False :=
  c.tree.false_of_withAngles (finish := fun _ _ => false) s hm
    (funext fun i => funext fun j => c.code.entry_pattern i j)
    (c.orientation.correct s hm hp c.signsValid) c.cutsValid (fun _ _ _ _ h => nomatch h)
    hI c.checked

/-- Each group contains the stored records for a block of 128 source indices. -/
def findFaceCase? {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    (groups : Array (List (FaceCase N bounds table))) (limit i : ℕ) : Option (FaceCase N bounds table) :=
  if i < limit then (groups[i / 128]?).bind (fun g => g.find? (fun c => c.index == i))
  else none

theorem index_of_findFaceCase? {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    {groups : Array (List (FaceCase N bounds table))} {limit i : ℕ} {c : FaceCase N bounds table}
    (h : findFaceCase? groups limit i = some c) : c.index = i := by
  unfold findFaceCase? at h
  split at h
  · obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.mp h
    have eqn := List.find?_some (p := fun a : FaceCase N bounds table => a.index == i) hg
    exact beq_iff_eq.mp eqn
  · contradiction

def faceIndices {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    (groups : Array (List (FaceCase N bounds table))) (limit : ℕ) : List ℕ :=
  (List.range limit).filter (fun i => (findFaceCase? groups limit i).isSome)

theorem mem_faceIndices_iff {N : ℕ} {bounds : ScaledIntervals.Bounds} {table : List ℕ}
    {groups : Array (List (FaceCase N bounds table))} {limit i : ℕ} :
    i ∈ faceIndices groups limit ↔ ∃ c, findFaceCase? groups limit i = some c := by
  rw [faceIndices, List.mem_filter, List.mem_range, Option.isSome_iff_exists]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hi
  simp only [findFaceCase?, Nat.not_lt.mpr hi, ite_false, reduceCtorEq, exists_false] at h

end LinePackings.DirectSubgraphs
