module

public import LinePackings.Certificates.Geometry.RotationPacking
public import LinePackings.Certificates.Geometry.RotationCorners
public import LinePackings.Certificates.Geometry.RotationLabels
public import LinePackings.Census.PackedDiskBridge.Replay

/-! # The common labels of a packed disk and its catalogue entry

Negating every assigned lift when the global orientation is reversed puts
both spherical face lists in the same orientation. Relative edge signs are
invariant under this simultaneous sign change.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk

structure Labelling (N K : ℕ) (l : PS) (t : ℕ) where
  orientation : Fin 2
  labels : ℕ
  permutation : Equiv.Perm (Fin N)
  switches : Fin N → Bool
  order : LinePackings.Certificates.Map.nv t = l.nx-K
  active : ∀ i, (permutation i).val < l.nx-K ↔ i.val < l.nx-K
  label : ∀ v, v < l.nx → ∃ h : quotient K v < N,
    labelAt labels v = 2*(permutation ⟨quotient K v,h⟩).val +
      ((sheet K v).xor (switches ⟨quotient K v,h⟩)).toNat
  darts : ∀ j, LinePackings.Certificates.Map.Dart t j ↔ j ∈ (allSeq l.faces).map (cornerE orientation.val labels)
  distinct : ((allSeq l.faces).map (cornerE orientation.val labels)).Nodup
  successor : ∀ c ∈ allSeq l.faces, LinePackings.Certificates.Map.nxt t (cornerE orientation.val labels c) =
    24*(cornerE orientation.val labels c/24) + cornerB orientation.val labels c

def Labelling.witness {N K t : ℕ} {l : PS} (L : Labelling N K l t) (idx : ℕ) : RotationWitness N :=
  ⟨idx,L.permutation.symm,fun i => (L.switches (L.permutation.symm i)).xor (decide (L.orientation.val = 1)),false⟩

end LinePackings.Census.PackedDisk

namespace LinePackings
open Census Census.PackedDisk Census.PackedDiskBridge

theorem SelectedPeeling.packedLabelling {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) {l : PS} {tab : List ℕ} {idx : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l idx) :
    Nonempty (Labelling N s.walk.length l (entry tab idx)) := by
  obtain ⟨o,LT,ho,hn,hb,hi,hm,hu,hs⟩ := hm.exists_rotation
  have hK := s.cycle_le_order_of_leaf
  have hN := s.leaf.next_vertex_le
  rw [← he.fresh] at hK hN
  obtain ⟨p,sw,hp,_,hv⟩ := exists_signed_label_perm hK (show l.nx-s.walk.length ≤ N by omega) hi hb
  have hnx := s.leaf.next_vertex_eq
  rw [← he.fresh] at hnx
  rw [show s.walk.length+(l.nx-s.walk.length) = l.nx by omega] at hv
  exact ⟨⟨⟨o,by omega⟩,LT,p,sw,hn,hp,hv,hm,hu,hs⟩⟩

end LinePackings
