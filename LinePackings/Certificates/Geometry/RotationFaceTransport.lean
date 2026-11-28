module

public import LinePackings.Certificates.Geometry.RotationDiskFacesPacking
public import LinePackings.Certificates.Geometry.RotationLabelling
public import LinePackings.Certificates.Geometry.RotationRelabel
import Mathlib.Data.Nat.Bitwise

/-! # Transporting the complete face list into the original disk labels

Every packed table face supplies an ordered word in the labelled disk or
in its reversed antipodal copy. Distinct target cycles and the total number
of corners then give a permutation of the two entire lists. Applying the
inverse signed labelling yields the face equality in `RotationWitness.Matches`.
-/

public section
namespace LinePackings.Census.PackedDisk
open PackedDiskBridge

private def tableFaces (o LT : ℕ) (fs : List (List ℕ)) : List (List ℕ) :=
  fs.flatMap fun f => [List.ofFn (diskLabels o LT f), List.ofFn (oppositeLabels (diskLabels o LT f))]

private theorem tableFaces_mass (o LT : ℕ) (fs : List (List ℕ)) :
    ((tableFaces o LT fs).map List.length).sum = 2*(fs.map List.length).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change ((List.ofFn (diskLabels o LT f) :: List.ofFn (oppositeLabels (diskLabels o LT f)) ::
      tableFaces o LT fs).map List.length).sum = _
    simp only [List.map_cons,List.sum_cons,List.length_ofFn,ih]
    omega

private theorem packed_flip (i : ℕ) (b a : Bool) :
    (2*i+b.toNat) ^^^ a.toNat = 2*i+(b.xor a).toNat := by
  have he : Even (2*i) := ⟨i,by omega⟩
  have ho : Odd (2*i+1) := ⟨i,rfl⟩
  cases b <;> cases a <;> simp [Nat.xor_one_of_even he,Nat.xor_one_of_odd ho]

private theorem pull_image {N K t : ℕ} {l : PS} (L : Labelling N K l t) (idx : ℕ)
    {v : ℕ} (hv : v < l.nx) (anti : Bool) :
    RotationWitness.mapCode (L.witness idx) ((labelAt L.labels v ^^^ L.orientation.val) ^^^ anti.toNat) =
      2*quotient K v + ((sheet K v).xor anti).toNat := by
  obtain ⟨h,he⟩ := L.label v hv
  let i : Fin N := ⟨quotient K v,h⟩
  let g := decide (L.orientation.val = 1)
  have hg : L.orientation.val = g.toNat := by
    have hh := L.orientation.isLt
    rcases show L.orientation.val = 0 ∨ L.orientation.val = 1 by omega with h | h <;> simp [g,h]
  rw [he,hg,packed_flip,packed_flip,RotationWitness.mapCode_signed]
  change 2*(L.permutation.symm (L.permutation i)).val +
    (((((sheet K v).xor (L.switches i)).xor g).xor anti).xor
      ((L.switches (L.permutation.symm (L.permutation i))).xor g)).toNat = _
  rw [Equiv.symm_apply_apply]
  have cancel (b c g a : Bool) : (((b.xor c).xor g).xor a).xor (c.xor g) = b.xor a := by
    cases b <;> cases c <;> cases g <;> cases a <;> rfl
  rw [cancel]

private theorem reverse_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    (List.ofFn v).reverse = List.ofFn (fun i => v i.rev) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.getElem_reverse hi,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg v
    apply Fin.ext
    simp only [Fin.rev, List.length_ofFn]
    omega

private def rawWord (K : ℕ) (f : List ℕ) (op : Bool) : List ℕ :=
  f.map fun v => 2*quotient K v + ((sheet K v).xor op).toNat

private theorem pair_pull {N K t : ℕ} {l : PS} (L : Labelling N K l t) (idx : ℕ)
    (f : List ℕ) (hf : ∀ v ∈ f, v < l.nx) :
    (List.ofFn (diskLabels L.orientation.val L.labels f)).map (RotationWitness.mapCode (L.witness idx)) = rawWord K f false ∧
    (List.ofFn (oppositeLabels (diskLabels L.orientation.val L.labels f))).map (RotationWitness.mapCode (L.witness idx)) =
      (rawWord K f true).reverse := by
  have each (a : Bool) (i : Fin f.length) :=
    pull_image L idx (hf _ (List.get_mem f i)) a
  have normal (a : Bool) : List.ofFn (fun i : Fin f.length =>
      RotationWitness.mapCode (L.witness idx) (diskLabels L.orientation.val L.labels f i ^^^ a.toNat)) = rawWord K f a := by
    calc
      _ = List.ofFn (fun i : Fin f.length => 2*quotient K (f.get i) + ((sheet K (f.get i)).xor a).toNat) :=
        congrArg List.ofFn (funext (each a))
      _ = _ := List.ofFn_getElem_eq_map f (fun v => 2*quotient K v + ((sheet K v).xor a).toNat)
  constructor
  · simpa only [List.map_ofFn,Function.comp_def,Bool.toNat_false,Nat.xor_zero] using normal false
  · rw [← normal true, reverse_ofFn, List.map_ofFn]
    rfl

private theorem pulled_faces {N K t : ℕ} {l : PS} (L : Labelling N K l t) (idx : ℕ)
    (s : RawState) (hvertex : ∀ f ∈ s.faces, ∀ v ∈ f, v < l.nx) :
    (tableFaces L.orientation.val L.labels s.faces).map (List.map (RotationWitness.mapCode (L.witness idx))) =
      rawLiftedFaces K s := by
  unfold tableFaces rawLiftedFaces gluedFaceWords
  rw [List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro f hf
  obtain ⟨a,b⟩ := pair_pull L idx f (hvertex _ hf)
  simp only [List.map_cons,List.map_nil,a,b,rawWord,List.map_map,List.map_reverse,
    Function.comp_def,Bool.xor_false,Bool.xor_true]

private theorem pull_catalogue {N K t : ℕ} {l : PS} (L : Labelling N K l t) (idx : ℕ)
    (e : CatalogueRotation N) :
    (e.faces.map (List.map Fin.val)).map (List.map (RotationWitness.mapCode (L.witness idx))) =
      (L.witness idx).mappedFaces e := by
  simp only [RotationWitness.mappedFaces,Labelling.witness,Bool.false_eq_true,ite_false,List.map_map,
    Function.comp_def]
  apply List.map_congr_left
  intro f _
  apply List.map_congr_left
  intro v _
  have hv : v.val/2 < N := by have := v.isLt; omega
  simp only [RotationWitness.mapCode,hv,dite_true]

private theorem mem_tableFaces {o LT : ℕ} {fs : List (List ℕ)} {g : List ℕ} :
    g ∈ tableFaces o LT fs ↔ ∃ f ∈ fs,
      g = List.ofFn (diskLabels o LT f) ∨ g = List.ofFn (oppositeLabels (diskLabels o LT f)) := by
  simp only [tableFaces,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]

private theorem normalized_map {fs gs : List (List ℕ)} (F : ℕ → ℕ)
    (hs : ∀ f ∈ fs, (f.map F).Nodup) (ht : ∀ g ∈ gs, (g.map F).Nodup)
    (h : (fs.map startAtLeast).Perm (gs.map startAtLeast)) :
    ((fs.map (List.map F)).map startAtLeast).Perm ((gs.map (List.map F)).map startAtLeast) := by
  let ψ (f : List ℕ) := startAtLeast (f.map F)
  have eqn (ls : List (List ℕ)) (hn : ∀ f ∈ ls, (f.map F).Nodup) :
      (ls.map startAtLeast).map ψ = (ls.map (List.map F)).map startAtLeast := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro f hf
    exact (startAtLeast_eq_of_isRotated (hn _ hf) ((rotated_startAtLeast f).map F)).symm
  rw [← eqn fs hs, ← eqn gs ht]
  exact h.map ψ

end LinePackings.Census.PackedDisk

namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge

/-- Transport a cover of the table words by the two signed lifts into the
full ordered-face permutation used by the geometric packing proofs. -/
theorem SelectedPeeling.packed_face_perm {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) {l : PS} (he : SameLeaf s.leaf.state l) {t idx : ℕ}
    (L : Labelling N s.walk.length l t) (e : CatalogueRotation N)
    (hcover : ∀ g ∈ e.faces, ∃ f ∈ s.leaf.state.faces,
      (g.map Fin.val).IsRotated (List.ofFn (diskLabels L.orientation.val L.labels f)) ∨
      (g.map Fin.val).IsRotated (List.ofFn (oppositeLabels (diskLabels L.orientation.val L.labels f))))
    (hdist : ((e.faces.map (List.map Fin.val)).map startAtLeast).Nodup)
    (hcount : (e.faces.map List.length).sum = 2*(s.leaf.state.faces.map List.length).sum) :
    ((rawLiftedFaces s.walk.length s.leaf.state).map startAtLeast).Perm
      (((L.witness idx).mappedFaces e).map startAtLeast) := by
  let fs := tableFaces L.orientation.val L.labels s.leaf.state.faces
  let gs := e.faces.map (List.map Fin.val)
  let F := RotationWitness.mapCode (L.witness idx)
  have hv (f) (hf : f ∈ s.leaf.state.faces) (v) (h : v ∈ f) : v < l.nx :=
    he.fresh ▸ s.leaf.disk_label_lt hf h
  have cov : ∀ g ∈ gs, ∃ f ∈ fs, f.IsRotated g := by
    intro word hw
    change word ∈ e.faces.map (List.map Fin.val) at hw
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hw
    obtain ⟨f,hf,ha | hb⟩ := hcover g hg
    · exact ⟨_,mem_tableFaces.mpr ⟨f,hf,Or.inl rfl⟩,ha.symm⟩
    · exact ⟨_,mem_tableFaces.mpr ⟨f,hf,Or.inr rfl⟩,hb.symm⟩
  have simple (g) (hg : g ∈ fs) : (g.map F).Nodup ∧ g ≠ [] := by
    obtain ⟨f,hf,hg⟩ := mem_tableFaces.mp hg
    obtain ⟨hn,hinj⟩ := s.leaf.disk_face_simple hf
    have rawSimple (a : Bool) : (rawWord s.walk.length f a).Nodup := by
      rw [rawWord, ← List.ofFn_getElem_eq_map, List.nodup_ofFn]
      intro i j h
      apply hinj
      have hi := Bool.toNat_le ((sheet s.walk.length (f.get i)).xor a)
      have hj := Bool.toNat_le ((sheet s.walk.length (f.get j)).xor a)
      change 2*quotient s.walk.length (f.get i) + ((sheet s.walk.length (f.get i)).xor a).toNat =
        2*quotient s.walk.length (f.get j) + ((sheet s.walk.length (f.get j)).xor a).toNat at h
      change quotient s.walk.length (f.get i) = quotient s.walk.length (f.get j)
      omega
    have hne : f.length ≠ 0 := by omega
    obtain ⟨a,b⟩ := pair_pull L idx f (hv _ hf)
    rcases hg with rfl | rfl
    · exact ⟨a.symm ▸ rawSimple false, fun h => hne (List.ofFn_eq_nil_iff.mp h)⟩
    · exact ⟨b.symm ▸ List.nodup_reverse.mpr (rawSimple true), fun h => hne (List.ofFn_eq_nil_iff.mp h)⟩
  have mass : (fs.map List.length).sum = (gs.map List.length).sum := by
    rw [show (fs.map List.length).sum = _ from tableFaces_mass _ _ _]
    simpa only [gs,List.map_map,Function.comp_def,List.length_map] using hcount.symm
  have h := normalized_faces_perm (fun f hf => ⟨(simple f hf).1.of_map _,(simple f hf).2⟩)
    hdist cov mass
  have h' := normalized_map F (fun f hf => (simple f hf).1) (fun g hg => by
    obtain ⟨f,hf,hr⟩ := cov g hg
    exact (hr.map F).nodup_iff.mp (simple f hf).1) h
  rw [← pulled_faces L idx s.leaf.state hv, ← pull_catalogue L idx e]
  exact h'

end LinePackings
