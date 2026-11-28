module

public import LinePackings.Certificates.Geometry.RotationDiskFaces
public import LinePackings.Certificates.Geometry.RotationPacking
public import LinePackings.Census.PackedDiskBridge.Replay
import Mathlib.Data.List.FinRange

/-! # Both packed face cycles for every face of the selected packing -/

public section
namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge

/-- The disk face has at least three corners and visits each projective line
at most once. Both facts concern the actual ordered contact face. -/
theorem BoundedPeelingLeaf.disk_face_simple {N K cap : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P K cap) {f : List ℕ} (hf : f ∈ leaf.state.faces) :
    3 ≤ f.length ∧ Function.Injective (fun i : Fin f.length => quotient K (f.get i)) := by
  obtain ⟨_,n,d,hn,_,_,_,hinj,_,_,he⟩ := leaf.ordered_face f hf
  have hlen : f.length = n := by
    simpa only [List.length_map, List.length_ofFn] using congrArg List.length he
  have hnames : f.map (quotient K) = List.ofFn (fun i => (leaf.permutation (d i).fst.1).val) := by
    simpa only [List.map_map,List.map_ofFn,Function.comp_def,encodeLiftedVertex] using
      congrArg (List.map Prod.fst) he
  refine ⟨hlen ▸ hn, List.nodup_ofFn.mp ?_⟩
  change (List.ofFn (fun i : Fin f.length => quotient K f[i.val])).Nodup
  rw [List.ofFn_getElem_eq_map, hnames]
  exact List.nodup_ofFn.mpr (fun i j h => hinj (leaf.permutation.injective (Fin.ext h)))

/-- The disk/census match places every actual disk face and its reversed
antipodal copy on face cycles of the packed table, with a common labelling
for all of them. -/
theorem SelectedPeeling.packed_faces_of_labeling {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hN : N ≤ 12) {l : PS} {t o LT : ℕ} (ho : o ≤ 1)
    (he : SameLeaf s.leaf.state l) (p : Equiv.Perm (Fin N)) (sw : Fin N → Bool)
    (hlabel : ∀ v, v < l.nx → ∃ h : quotient s.walk.length v < N,
      labelAt LT v = 2*(p ⟨quotient s.walk.length v,h⟩).val +
        ((sheet s.walk.length v).xor (sw ⟨quotient s.walk.length v,h⟩)).toNat)
    (hmask : ∀ j, LinePackings.Certificates.Map.Dart t j ↔ j ∈ (allSeq l.faces).map (cornerE o LT))
    (hsucc : ∀ c ∈ allSeq l.faces, LinePackings.Certificates.Map.nxt t (cornerE o LT c) =
      24*(cornerE o LT c/24) + cornerB o LT c)
    (hclosed : ∀ d, LinePackings.Certificates.Map.Dart t d → LinePackings.Certificates.Map.Dart t (LinePackings.Certificates.Map.nxt t d))
    {f : List ℕ} (hf : f ∈ s.leaf.state.faces) :
    LinePackings.Certificates.Map.Face t (faceDarts (diskLabels o LT f)) ∧
      LinePackings.Certificates.Map.Face t (faceDarts (oppositeLabels (diskLabels o LT f))) := by
  have exposed (i : Fin f.length) :
      ∃ j : Fin N, j.val = quotient s.walk.length (f.get i) ∧
        labelAt LT (f.get i) / 2 = (p j).val := by
    obtain ⟨h,hh⟩ := hlabel (f.get i) (he.fresh ▸ s.leaf.disk_label_lt hf (List.get_mem f i))
    refine ⟨⟨_,h⟩,rfl,?_⟩
    rw [hh]
    have := Bool.toNat_le ((sheet s.walk.length (f.get i)).xor (sw ⟨_,h⟩))
    omega
  obtain ⟨hn,hinj⟩ := s.leaf.disk_face_simple hf
  have hface : packFace f ∈ l.faces := by
    rw [he.encoded]
    exact List.mem_map.mpr ⟨f,List.mem_reverse.mpr hf,rfl⟩
  apply diskFaces_of_rotation ho hmask hsucc hclosed f hface hn
  · have h := s.leaf.disk_face_length_le hf
    omega
  · intro v hv
    have h := s.leaf.disk_label_lt hf hv
    have := s.leaf.next_vertex_le
    have := s.length_le_order
    omega
  · intro i
    obtain ⟨j,_,hj⟩ := exposed i
    have := (p j).isLt
    omega
  · intro i j e
    obtain ⟨a,ha,ea⟩ := exposed i
    obtain ⟨b,hb,eb⟩ := exposed j
    have h : a = b := p.injective (Fin.ext (ea.symm.trans ((congrArg (· / 2) e).trans eb)))
    exact hinj (ha.symm.trans ((congrArg Fin.val h).trans hb))

theorem SelectedPeeling.exists_packedDiskFaces {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hN : N ≤ 12) {l : PS} {tab : List ℕ} {idx : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l idx)
    (hclosed : ∀ d, LinePackings.Certificates.Map.Dart (entry tab idx) d →
      LinePackings.Certificates.Map.Dart (entry tab idx) (LinePackings.Certificates.Map.nxt (entry tab idx) d)) :
    ∃ o LT : ℕ, o ≤ 1 ∧ ∃ p : Equiv.Perm (Fin N), ∃ sw : Fin N → Bool,
      (∀ v, v < l.nx → ∃ h : quotient s.walk.length v < N,
        labelAt LT v = 2*(p ⟨quotient s.walk.length v,h⟩).val +
          ((sheet s.walk.length v).xor (sw ⟨quotient s.walk.length v,h⟩)).toNat) ∧
      ∀ f ∈ s.leaf.state.faces,
        LinePackings.Certificates.Map.Face (entry tab idx) (faceDarts (diskLabels o LT f)) ∧
        LinePackings.Certificates.Map.Face (entry tab idx) (faceDarts (oppositeLabels (diskLabels o LT f))) := by
  obtain ⟨o,LT,ho,_,hb,hs,hmask,_,hn⟩ := hm.exists_rotation
  have hge := s.cycle_le_order_of_leaf
  have hhi := s.leaf.next_vertex_le
  rw [← he.fresh] at hge hhi
  have hused : l.nx-s.walk.length ≤ N := by omega
  obtain ⟨p,sw,_,_,hp⟩ := exists_signed_label_perm hge hused hs hb
  have hnx := s.leaf.next_vertex_eq
  rw [← he.fresh] at hnx
  have heq : s.walk.length + (l.nx - s.walk.length) = l.nx := by omega
  rw [heq] at hp
  exact ⟨o,LT,ho,p,sw,hp,fun _ hf => s.packed_faces_of_labeling hN ho he p sw hp hmask hn hclosed hf⟩

end LinePackings
