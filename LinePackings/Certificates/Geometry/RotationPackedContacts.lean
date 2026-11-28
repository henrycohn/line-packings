module

public import LinePackings.Certificates.Geometry.RotationLabelling
public import LinePackings.Certificates.Geometry.RotationCorners
public import LinePackings.Certificates.Geometry.RotationWord
public import LinePackings.Certificates.Geometry.GramContacts
public import LinePackings.Census.PackedDiskBridge.Replay
import LinePackings.Geometry.Contact.ContactNormalization
import Mathlib.Data.Nat.Bitwise

/-! # Geometric realization of the darts at a packed census leaf

The certificate assigns signed labels to the vertices of the actual disk.
At each packed dart its two labels come from two consecutive vertices of a
face of the packing. The same signed permutation is used for every dart,
and extends over the isolated lines.
-/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge Certificates

private theorem dartBetween_labels (i j : ℕ) (a b : Bool) :
    dartBetween (2*i+a.toNat) (2*j+b.toNat) = 24*i+2*j+(a.xor b).toNat := by
  have e : Even (2*j) := ⟨j,by omega⟩
  have o : Odd (2*j+1) := ⟨j,rfl⟩
  cases a <;> cases b <;>
    simp [dartBetween,Nat.xor_one_of_even e,Nat.xor_one_of_odd o,
      show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega] <;> omega

private def toTable {N : ℕ} (p : Equiv.Perm (Fin N)) (s : Fin N → Bool)
    (v : LiftedVertex N) : LiftedVertex N := (p v.1,v.2.xor (s v.1))

private theorem point_toTable {N : ℕ} (X : Configuration 3 N)
    (p : Equiv.Perm (Fin N)) (s : Fin N → Bool) (global : Bool) (v : LiftedVertex N) :
    liftedPoint (fun i => signValue ((s (p.symm i)).xor global) • X (p.symm i)) (toTable p s v) =
      signValue global • liftedPoint X v := by
  rcases v with ⟨i,b⟩
  cases b <;> cases hs : s i <;> cases global <;> simp [toTable,liftedPoint,hs,signValue]

private theorem inner_global (b : Bool) (x y : Space 3) :
    inner ℝ (signValue b • x) (signValue b • y) = inner ℝ x y := by
  cases b <;> simp [signValue]

/-- The exact disk/census join gives the whole packing in the labels of the
packed table. This produces its signed Gram data directly from the disk. -/
theorem SelectedPeeling.packedContacts_of_labelling {N cap t : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) {l : PS} (idx : ℕ)
    (he : SameLeaf s.leaf.state l) (L : Labelling N s.walk.length l t) :
    Congruent s.packing.val (s.inRotation (L.witness idx)) ∧
      PackedContacts (s.inRotation (L.witness idx)) t ∧
      ∀ i : Fin N, (contactNeighbors (s.inRotation (L.witness idx)) i).Nonempty ↔ i.val < LinePackings.Certificates.Map.nv t := by
  let o := L.orientation.val
  let LT := L.labels
  let p := L.permutation
  let sw := L.switches
  let flip := decide (o = 1)
  have ho : o ≤ 1 := by have := L.orientation.isLt; dsimp [o]; omega
  let used := s.leaf.state.nextVertex-s.walk.length
  have horder : LinePackings.Certificates.Map.nv t = s.leaf.state.nextVertex-s.walk.length := L.order.trans (congrArg (·-s.walk.length) he.fresh)
  have hused : used ≤ N := by dsimp only [used]; have h := s.leaf.next_vertex_le; omega
  have hp (i : Fin N) : (p i).val < used ↔ i.val < used := by
    simpa only [p,used,he.fresh] using L.active i
  have hlabel := L.label
  let w := L.witness idx
  let X := s.inRotation w
  let image := toTable p sw
  let code (u : LiftedVertex N) := 2*(image u).1.val + (image u).2.toNat
  have hc : Congruent s.leaf.indexed.val X := (congruent_reindex _ p.symm).trans
    (congruent_signs _ _ (fun j => signValue_unit ((sw (p.symm j)).xor flip)))
  have hX : IsLinePacking X := isLinePacking_of_coherence_lt_one X (hc.unit_norm s.leaf.indexed.property.1)
    (hc.coherence_eq ▸ s.leaf.indexed.property.coherence_lt_one)
  have hactive (i : Fin N) : (contactNeighbors X i).Nonempty ↔ i.val < LinePackings.Certificates.Map.nv t := by
    have hi := hp (p.symm i)
    rw [p.apply_symm_apply] at hi
    rw [horder]
    exact (s.support_of_rotation w i).trans hi.symm
  have hlen (f) (hf : f ∈ s.leaf.state.faces) : f.length < 32 := by
    have := s.leaf.disk_face_length_le hf
    omega
  have hsmall (f) (hf : f ∈ s.leaf.state.faces) (v) (hv : v ∈ f) : v < 32 := by
    have := s.leaf.disk_label_lt hf hv
    have := s.leaf.next_vertex_le
    have := s.length_le_order
    omega
  have read (f) (hf : f ∈ s.leaf.state.faces) (i : Fin f.length) (V : LiftedVertex N)
      (hV : encodeLiftedVertex V = (quotient s.walk.length (f.get i),sheet s.walk.length (f.get i))) :
      labelAt LT (f.get i) = code V := by
    have hlt := s.leaf.disk_label_lt hf (List.get_mem f i)
    obtain ⟨hq,hg⟩ := hlabel (f.get i) (by rwa [he.fresh])
    have hv : V.1 = ⟨_,hq⟩ := Fin.ext (congrArg Prod.fst hV)
    have hs : V.2 = sheet s.walk.length (f.get i) := congrArg Prod.snd hV
    simpa only [code,image,toTable,hv,hs] using hg
  have fromPair (u v : LiftedVertex N) (hadj : (liftedContactGraph s.leaf.indexed.val).Adj u v) :
      let d := dartBetween (code u) (code v)
      d / 24 < LinePackings.Certificates.Map.nv t ∧ LinePackings.Certificates.Map.hd d < LinePackings.Certificates.Map.nv t ∧
      mapGram X (d/24) (LinePackings.Certificates.Map.hd d) = LinePackings.Certificates.Map.sgnR d * coherence X := by
    let i := (image u).1
    let j := (image v).1
    let b := (image u).2.xor (image v).2
    have heq : dartBetween (code u) (code v) = 24*i.val+2*j.val+b.toNat := dartBetween_labels ..
    have hi := i.isLt
    have hj := j.isLt
    have hb := Bool.toNat_le b
    have htail : (24*i.val+2*j.val+b.toNat)/24 = i.val := by omega
    have hhead : LinePackings.Certificates.Map.hd (24*i.val+2*j.val+b.toNat) = j.val := by
      change ((24*i.val+2*j.val+b.toNat)%24)/2 = j.val
      omega
    have hpos := liftedContactGraph_adj_contactNeighbor s.leaf.indexed.property.1 hadj
    have hneg := liftedContactGraph_adj_contactNeighbor s.leaf.indexed.property.1 hadj.symm
    have hai : i.val < used := (hp u.1).mpr ((s.leaf.active_iff u.1).mp ⟨v.1,hpos⟩)
    have haj : j.val < used := (hp v.1).mpr ((s.leaf.active_iff v.1).mp ⟨u.1,hneg⟩)
    dsimp only
    rw [heq,htail,hhead]
    refine ⟨horder ▸ hai,horder ▸ haj,?_⟩
    have hdot : inner ℝ (liftedPoint X (image u)) (liftedPoint X (image v)) = coherence X := by
      rw [show liftedPoint X (image u) = _ from point_toTable s.leaf.indexed.val p sw flip u,
        show liftedPoint X (image v) = _ from point_toTable s.leaf.indexed.val p sw flip v,inner_global,hadj.2,hc.coherence_eq]
    have hpar : (24*i.val+2*j.val+b.toNat)%2 = b.toNat := by omega
    rw [mapGram,dot3_mapCoordinates,LinePackings.Certificates.Map.sgnR,hpar]
    change inner ℝ (X i) (X j) = _
    change inner ℝ (if (image u).2 then -X i else X i) (if (image v).2 then -X j else X j) = _ at hdot
    cases hu : (image u).2 <;> cases hv : (image v).2 <;>
      simp_all only [b,Bool.xor_false,Bool.xor_true,Bool.not_false,Bool.not_true,
        Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,ite_false,ite_true,Nat.one_ne_zero,
        inner_neg_left,inner_neg_right,neg_neg,one_mul,neg_one_mul,neg_eq_iff_eq_neg]
  have dart (d : ℕ) (hd : LinePackings.Certificates.Map.Dart t d) :
      d/24 < LinePackings.Certificates.Map.nv t ∧ LinePackings.Certificates.Map.hd d < LinePackings.Certificates.Map.nv t ∧
      mapGram X (d/24) (LinePackings.Certificates.Map.hd d) = LinePackings.Certificates.Map.sgnR d * coherence X := by
    obtain ⟨c,hcocc,rfl⟩ := List.mem_map.mp ((L.darts d).mp hd)
    rw [he.encoded,mem_allSeq_packFaces hlen] at hcocc
    obtain ⟨f,hf,i,rfl⟩ := hcocc
    have hcorner := (packFace_corner_codes o LT f (hlen _ hf) (hsmall _ hf) i).1
    rw [hcorner,cE_eq_dartBetween ho]
    obtain ⟨V,A,B,hV,hA,hB,hVA,hVB⟩ := s.leaf.disk_corner hf
      (show (f.get i, f.get ((finRotate f.length).symm i),f.get (finRotate f.length i)) ∈ cyclicCorners f from
        List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [read f hf _ V hV,read f hf _ A hA,read f hf _ B hB]
    split
    · exact fromPair V B hVB
    · exact fromPair V A hVA
  exact ⟨s.leaf.congruent.trans hc,
    ⟨hX,horder ▸ hused,fun d h => ⟨(dart d h).1,(dart d h).2.1⟩,fun d h => (dart d h).2.2⟩,hactive⟩

/-- Read the contacts straight from an actual disk and its certified row. -/
theorem SelectedPeeling.exists_packedContacts {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hn : N ≤ 12) {l : PS} {tab : List ℕ} {idx : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l idx) :
    ∃ w : RotationWitness N, w.which = idx ∧ Congruent s.packing.val (s.inRotation w) ∧
      PackedContacts (s.inRotation w) (entry tab idx) ∧
      ∀ i : Fin N, (contactNeighbors (s.inRotation w) i).Nonempty ↔ i.val < LinePackings.Certificates.Map.nv (entry tab idx) := by
  obtain ⟨L⟩ := s.packedLabelling he hm
  exact ⟨L.witness idx,rfl,s.packedContacts_of_labelling hn idx he L⟩

end LinePackings
