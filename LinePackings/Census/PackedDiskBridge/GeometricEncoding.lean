module

public import LinePackings.Census.PackedDiskBridge.Structure
public import LinePackings.Geometry.BoundedPeelingLeaves

/-! # Decoding the packed face words of the geometric terminal

The ordered faces are indexed by distinct lines of the original packing.
The two-sheeted disk therefore has fewer than 32 labels on each face
and fewer than 32 positions in a face word.
-/

public section
namespace LinePackings.Census.PackedDiskBridge

theorem face_fits_of_bounded_leaf {N K cap : ℕ} {P : LinePacking 3 N}
    (l : BoundedPeelingLeaf P K cap) (hN : N ≤ 12) (hK : K ≤ N)
    (word : List ℕ) (hw : word ∈ l.state.faces) :
    word.length < 32 ∧ ∀ a ∈ word, a < 32 := by
  obtain ⟨x,n,d,_,hn,_,_,_,_,_,he⟩ := l.ordered_face word hw
  have hlen := congrArg List.length he
  simp only [List.length_map, List.length_ofFn] at hlen
  refine ⟨by omega,?_⟩
  intro a ha
  have hm : (quotient K a, sheet K a) ∈ word.map (fun j => (quotient K j, sheet K j)) :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [he] at hm
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
  have hq : (l.permutation (d i).fst.1).val = quotient K a := congrArg Prod.fst hi
  have hb := (l.permutation (d i).fst.1).isLt
  unfold quotient at hq
  split at hq <;> omega

theorem sameLeaf_of_bounded_leaf {N K cap : ℕ} {P : LinePacking 3 N}
    (l : BoundedPeelingLeaf P K cap) (hN : N ≤ 12) (hK : K ≤ N) :
    SameLeaf l.state (encodeState N K l.state) :=
  encodeState_terminal l.terminal (face_fits_of_bounded_leaf l hN hK)

end LinePackings.Census.PackedDiskBridge
