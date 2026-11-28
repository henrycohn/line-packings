module

public import LinePackings.Certificates.Geometry.RotationDiskFacesPacking
public import LinePackings.Certificates.Geometry.RotationFaceOrbits
import LinePackings.Geometry.Topology.CyclicOrderTools

/-! # Every packed face comes from the geometric disk

The leaf accounts for every positive-sheet dart by one disk corner. A face
entirely on the other sheet has positive edges, so its reversed antipodal
edge has a positive-sheet tail. In both cases the deterministic face walk
identifies the whole cycle up to rotation.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk
open LinePackings.Certificates.Map PackedDiskBridge

def diskDartFaces (o LT : ℕ) (fs : List (List ℕ)) : List (List ℕ) :=
  fs.flatMap fun f => [faceDarts (diskLabels o LT f),faceDarts (oppositeLabels (diskLabels o LT f))]

/-- Antipodal reversal of one lifted directed edge. -/
noncomputable def oppositeLiftedDart (d : ℕ) : ℕ :=
  288 * ((d / 288 + d + 1) % 2) + rev (d % 288)

private theorem flip_edge_fields : ∀ (a b : Fin 24) (o : Fin 2),
    (a.val % 2 = o.val →
      liftBetween (a.val ^^^ o.val) (b.val ^^^ o.val) = dartBetween a b) ∧
    (a.val % 2 ≠ o.val →
      liftBetween ((a.val ^^^ o.val) ^^^ 1) ((b.val ^^^ o.val) ^^^ 1) = dartBetween a b) ∧
    oppositeLiftedDart (liftBetween a b) = liftBetween (b.val ^^^ 1) (a.val ^^^ 1) := by
  decide +kernel

private theorem opposite_occurs {n : ℕ} {v : Fin n → ℕ} (hv : ∀ i, v i < 24)
    {d : ℕ} (hd : d ∈ faceDarts v) : oppositeLiftedDart d ∈ faceDarts (oppositeLabels v) := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  apply List.mem_ofFn.mpr
  refine ⟨(finRotate n i).rev, ?_⟩
  change liftBetween (_ ^^^ 1) (_ ^^^ 1) = _
  rw [Fin.rev_rev,finRotate_rev_finRotate,Fin.rev_rev]
  exact (flip_edge_fields ⟨_,hv i⟩ ⟨_,hv (finRotate n i)⟩ 0).2.2.symm

private theorem both_corners {o LT : ℕ} {f : List ℕ} (ho : o ≤ 1) (hlen : f.length < 32)
    (hv : ∀ v ∈ f, v < 32) (hs : ∀ i : Fin f.length, labelAt LT (f.get i) < 24) (i : Fin f.length) :
    let key := cornerE o LT (packFace f, i.val)
    key ∈ faceDarts (diskLabels o LT f) ∨ key ∈ faceDarts (oppositeLabels (diskLabels o LT f)) := by
  dsimp only
  rw [(packFace_corner_codes o LT f hlen hv i).1,cE_eq_dartBetween ho]
  let prev := (finRotate f.length).symm i
  let next := finRotate f.length i
  split
  next h =>
    refine Or.inl (List.mem_ofFn.mpr ⟨i,?_⟩)
    exact (flip_edge_fields ⟨_,hs i⟩ ⟨_,hs next⟩ ⟨o,by omega⟩).1 h
  next h =>
    refine Or.inr (List.mem_ofFn.mpr ⟨i.rev,?_⟩)
    change liftBetween ((labelAt LT (f.get i.rev.rev) ^^^ o) ^^^ 1)
      ((labelAt LT (f.get (finRotate f.length i.rev).rev) ^^^ o) ^^^ 1) = _
    have hprev : (finRotate f.length i.rev).rev = prev :=
      (finRotate f.length).injective ((finRotate_rev_finRotate i.rev).trans
        ((Fin.rev_rev i).trans ((finRotate f.length).apply_symm_apply i).symm))
    rw [Fin.rev_rev,hprev]
    exact (flip_edge_fields ⟨_,hs i⟩ ⟨_,hs prev⟩ ⟨o,by omega⟩).2.1 h

/-- Each projected dart occurs with a positive tail on one of the two
oriented lifts of a raw disk face. -/
theorem exists_disk_face_of_positive_dart {t o LT : ℕ} {fs : List (List ℕ)}
    (ho : o ≤ 1) (hlen : ∀ f ∈ fs, f.length < 32) (hv : ∀ f ∈ fs, ∀ v ∈ f, v < 32)
    (hs : ∀ f ∈ fs, ∀ i : Fin f.length, labelAt LT (f.get i) < 24)
    (hmask : ∀ j, Dart t j ↔ j ∈ (allSeq (fs.reverse.map packFace)).map (cornerE o LT))
    {d : ℕ} (hd : Dart t d) : ∃ g ∈ diskDartFaces o LT fs, d ∈ g := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ((hmask d).mp hd)
  obtain ⟨f,hf,i,rfl⟩ := (mem_allSeq_packFaces hlen _).mp hc
  rcases both_corners ho (hlen _ hf) (hv _ hf) (hs _ hf) i with h | h
  · exact ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩,h⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨f,hf,by simp⟩,h⟩

private theorem all_opposites {o LT : ℕ} {fs : List (List ℕ)} (ho : o ≤ 1)
    (hs : ∀ f ∈ fs, ∀ i : Fin f.length, labelAt LT (f.get i) < 24)
    {d : ℕ} {g : List ℕ} (hg : g ∈ diskDartFaces o LT fs) (hd : d ∈ g) :
    ∃ g' ∈ diskDartFaces o LT fs, oppositeLiftedDart d ∈ g' := by
  have small : ∀ a : Fin 24, ∀ bit : Fin 2, (a.val ^^^ bit.val) < 24 := by decide +kernel
  obtain ⟨f,hf,hg⟩ := List.mem_flatMap.mp hg
  let v := diskLabels o LT f
  have hv (i) : v i < 24 := small ⟨_,hs _ hf i⟩ ⟨o,by omega⟩
  rcases List.mem_cons.mp hg with rfl | h
  · exact ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ List.mem_cons_self⟩,opposite_occurs hv hd⟩
  · obtain rfl := List.mem_singleton.mp h
    refine ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩,?_⟩
    have h := opposite_occurs (v := oppositeLabels v) (fun i => small ⟨v i.rev,hv _⟩ 1) hd
    have e : oppositeLabels (oppositeLabels v) = v := by
      funext i
      simp [oppositeLabels,Nat.xor_assoc]
    rwa [e] at h

/-- An arbitrary primitive packed face occurs among these geometric face
words, for either initial sheet and any cyclic choice of start. -/
theorem exists_rotated_disk_face {t o LT : ℕ} {fs : List (List ℕ)}
    (ho : o ≤ 1) (hlen : ∀ f ∈ fs, f.length < 32) (hv : ∀ f ∈ fs, ∀ v ∈ f, v < 32)
    (hs : ∀ f ∈ fs, ∀ i : Fin f.length, labelAt LT (f.get i) < 24)
    (hmask : ∀ j, Dart t j ↔ j ∈ (allSeq (fs.reverse.map packFace)).map (cornerE o LT))
    (hfaces : ∀ g ∈ diskDartFaces o LT fs, Face t g)
    (hrev : ∀ d, Dart t d → Dart t (rev d))
    (hdet : ∀ ⦃d e e'⦄, FStep t d e → FStep t d e' → e = e')
    {f : List ℕ} (hf : Face t f) : ∃ g ∈ diskDartFaces o LT fs, f.IsRotated g := by
  have find {d} (hd : d ∈ f) (h : ∃ g ∈ diskDartFaces o LT fs, d ∈ g) :
      ∃ g ∈ diskDartFaces o LT fs, f.IsRotated g := by
    obtain ⟨g,hg,hmem⟩ := h
    exact ⟨g,hg,hf.isRotated_of_mem (hfaces g hg) hdet hd hmem⟩
  have pos {d} (hd : d ∈ f) (hlt : LDart t d) (hz : d / 288 = 0) :
      ∃ g ∈ diskDartFaces o LT fs, f.IsRotated g := by
    have hd' := (ldart_iff.mp hlt).2
    rw [Nat.mod_eq_of_lt (by omega : d < 288)] at hd'
    exact find hd (exists_disk_face_of_positive_dart ho hlen hv hs hmask hd')
  obtain ⟨d,e,rest,hfword⟩ : ∃ d e rest, f = d::e::rest := by
    have hn := hf.1
    cases f with
    | nil => simp at hn
    | cons a rest => cases rest with
      | nil => simp at hn
      | cons b tail => exact ⟨_,_,_,rfl⟩
  have hde : FStep t d e := (show WalkFrom t (lastN (d::e::rest)) (d::e::rest) from hfword ▸ hf.2.1).2.1
  obtain ⟨hD,hE,hsheets,_⟩ := fstep_iff.mp hde
  have memD : d ∈ f := hfword ▸ List.mem_cons_self
  have memE : e ∈ f := hfword ▸ (by simp)
  by_cases hd0 : d/288 = 0
  · exact pos memD hD hd0
  by_cases he0 : e/288 = 0
  · exact pos memE hE he0
  obtain ⟨hdR,hvalid⟩ := ldart_iff.mp hD
  have heR := (ldart_iff.mp hE).1
  have hpositive := exists_disk_face_of_positive_dart ho hlen hv hs hmask (hrev _ hvalid)
  obtain ⟨g,hg,hprev⟩ := hpositive
  obtain ⟨g',hg',hop⟩ := all_opposites ho hs hg hprev
  have flips : ∀ x : Fin 576, x.val / 288 = 1 → x.val % 2 = 0 →
      oppositeLiftedDart (rev (x.val % 288)) = x.val := by decide +kernel
  have h1 : d / 288 = 1 := by omega
  have h2 : d % 2 = 0 := by omega
  rw [flips ⟨d,hdR⟩ h1 h2] at hop
  exact find memD ⟨_,hg',hop⟩

end LinePackings.Census.PackedDisk
