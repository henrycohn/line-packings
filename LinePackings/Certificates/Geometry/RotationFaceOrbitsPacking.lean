module

public import LinePackings.Certificates.Geometry.RotationFaceOrbits
public import LinePackings.Geometry.Peeling.BoundedCatalogueFaces

/-! # A packed face as an ordered face of the original packing -/

@[expose] public section

namespace LinePackings
open Census LinePackings.Certificates.Map

/-- Map a lifted vertex of the geometric packing to its signed catalogue label.
The permutation and switch in the disk witness both act on the whole packing. -/
def BoundedPeelingLeaf.rotationVertexCode {N cap k : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P k cap) (w : RotationWitness N) (u : LiftedVertex N) :
    Fin (2*N) :=
  let i := w.permutation.symm (leaf.permutation u.1)
  let b := (u.2.xor (leaf.switches u.1)).xor (w.switches i)
  ⟨2*i.val + b.toNat, by have hi := i.isLt; have hb := Bool.toNat_le b; omega⟩

theorem BoundedPeelingLeaf.rotationVertexCode_rotationLift {N cap k : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P k cap) (w : RotationWitness N) (v : Fin (2*N)) :
    leaf.rotationVertexCode w (leaf.rotationLift w (decodeRotationVertex v)) = v := by
  apply Fin.ext
  simp only [BoundedPeelingLeaf.rotationVertexCode,BoundedPeelingLeaf.rotationLift,
    Equiv.apply_symm_apply,Equiv.symm_apply_apply,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  change 2 * (v.val / 2) + (decide (v.val % 2 = 1)).toNat = v.val
  by_cases hb : v.val % 2 = 1 <;> simp [hb] <;> omega

/-- The face is in the original spherical embedding. The last condition
identifies its entire boundary in order using the packed signed vertex labels. -/
structure PackedFaceBoundary {N : ℕ} (P : LinePacking 3 N) (label : LiftedVertex N → ℕ)
    (words : List ℕ) where
  base : ContactFaceBase P
  length : ℕ
  darts : Fin length → ContactDart P
  length_ge_three : 3 ≤ length
  length_le_order : length ≤ N
  head_tail : ∀ i, (darts i).snd = (darts (finRotate length i)).fst
  injective : Function.Injective (fun i => (darts i).fst.1)
  vertices : Set.range (fun i => (darts i).fst) = contactFaceVertices P base
  arcs : ∀ i, sphereContactArc P (darts i) ⊆ frontier (contactFace P base)
  ordered : words.IsRotated (List.ofFn (fun i => label (darts i).fst))

/-- Transport an identified packed face word through the complete checked
rotation match. The same reversal applies to the entire face. -/
theorem BoundedPeelingLeaf.packedFaceBoundary {N cap k : ℕ} {P : LinePacking 3 N}
    (leaf : BoundedPeelingLeaf P k cap) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry k leaf.state) (encode : Fin (2*N) → ℕ) {f : List ℕ}
    (he : ∃ word ∈ entry.faces, (f.map tailLabel).IsRotated (word.map encode)) :
    Nonempty (PackedFaceBoundary P (encode ∘ leaf.rotationVertexCode w)
      (if w.reverse then (f.map tailLabel).reverse else f.map tailLabel)) := by
  obtain ⟨word,hw,hlabels⟩ := he
  obtain ⟨x,n,d,hn₁,hn₂,hhead,hinj,hrange,harcs,horder⟩ :=
    leaf.exists_rotation_ordered_face hm hw
  refine ⟨⟨x,n,d,hn₁,hn₂,hhead,hinj,hrange,harcs,?_⟩⟩
  have rel := horder.map (encode ∘ leaf.rotationVertexCode w)
  cases hb : w.reverse <;>
    simp only [hb,Bool.false_eq_true,ite_true,ite_false,List.map_reverse,List.map_map,
      List.map_ofFn,Function.comp_def,BoundedPeelingLeaf.rotationVertexCode_rotationLift] at rel ⊢
  · exact hlabels.trans rel
  · exact hlabels.reverse.trans rel

end LinePackings
