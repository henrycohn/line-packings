module

public import LinePackings.Certificates.Geometry.RotationDarts
public import LinePackings.Census.CyclicCorners
import LinePackings.Geometry.ShortestAntipodalWalks

/-! # Disk labels along the selected packing's actual face cycles -/

public section
namespace LinePackings
open Census

variable {N cap K : ℕ} {P : LinePacking 3 N}

@[expose] def BoundedPeelingLeaf.indexLift (leaf : BoundedPeelingLeaf P K cap)
    (u : LiftedVertex N) : LiftedVertex N :=
  (leaf.permutation u.1,u.2.xor (leaf.switches u.1))

theorem BoundedPeelingLeaf.indexLift_adj (leaf : BoundedPeelingLeaf P K cap)
    {u v : LiftedVertex N} (h : (liftedContactGraph P.val).Adj u v) :
    (liftedContactGraph leaf.indexed.val).Adj (leaf.indexLift u) (leaf.indexLift v) :=
  (leaf.lifted_adj_iff u v).mpr h

/-- The cyclic predecessor and successor of every disk label are its actual
positive lifted contacts in the indexed packing. -/
theorem BoundedPeelingLeaf.disk_corner (leaf : BoundedPeelingLeaf P K cap)
    {f : List ℕ} (hf : f ∈ leaf.state.faces) {v a b : ℕ} (hk : (v,a,b) ∈ cyclicCorners f) :
    ∃ V A B : LiftedVertex N,
      encodeLiftedVertex V = (quotient K v,sheet K v) ∧
      encodeLiftedVertex A = (quotient K a,sheet K a) ∧
      encodeLiftedVertex B = (quotient K b,sheet K b) ∧
      (liftedContactGraph leaf.indexed.val).Adj V A ∧
      (liftedContactGraph leaf.indexed.val).Adj V B := by
  obtain ⟨_,n,d,_,_,_,hs,_,_,_,hd⟩ := leaf.ordered_face f hf
  let name (v : ℕ) := (quotient K v,sheet K v)
  let vertex (j : Fin n) := leaf.indexLift (d j).fst
  have hnames : f.map name = List.ofFn (fun j => encodeLiftedVertex (vertex j)) := hd
  have corner : (name v,name a,name b) ∈ cyclicCorners (f.map name) := by
    rw [cyclicCorners_map]
    exact List.mem_map_of_mem hk
  rw [hnames,mem_cyclicCorners_ofFn] at corner
  obtain ⟨i,hv,ha,hb⟩ := corner
  let prev := (finRotate n).symm i
  let next := finRotate n i
  refine ⟨vertex i,vertex prev,vertex next,hv,ha,hb,?_,?_⟩
  · have h := leaf.indexLift_adj (d prev).adj
    rw [hs,show finRotate n prev = i from (finRotate n).apply_symm_apply i] at h
    exact h.symm
  · have h := leaf.indexLift_adj (d i).adj
    rwa [hs] at h

theorem BoundedPeelingLeaf.disk_label_lt (leaf : BoundedPeelingLeaf P K cap)
    {f : List ℕ} (hf : f ∈ leaf.state.faces) {v : ℕ} (hv : v ∈ f) :
    v < leaf.state.nextVertex := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
  have hmem : (v, f.get ((finRotate f.length).symm i),f.get (finRotate f.length i)) ∈ cyclicCorners f := by
    apply List.mem_ofFn.mpr
    exact ⟨i,by rw [hi]⟩
  obtain ⟨V,A,_,hen,_,_,ha,_⟩ := leaf.disk_corner hf hmem
  have hactive := (leaf.active_iff V.1).mp
    ⟨A.1,liftedContactGraph_adj_contactNeighbor leaf.indexed.property.1 ha⟩
  have hq : V.1.val = quotient K v := congrArg Prod.fst hen
  rw [hq] at hactive
  have hn := leaf.next_vertex_eq
  unfold quotient at hactive
  split at hactive <;> omega

theorem BoundedPeelingLeaf.disk_face_length_le (leaf : BoundedPeelingLeaf P K cap)
    {f : List ℕ} (hf : f ∈ leaf.state.faces) : f.length ≤ N := by
  obtain ⟨_,n,_,_,hn,_,_,_,_,_,hd⟩ := leaf.ordered_face f hf
  have hs := congrArg List.length hd
  simp only [List.length_map,List.length_ofFn] at hs
  exact hs ▸ hn

/-- The shortest antipodal walk visits `K` distinct active lines. -/
theorem SelectedPeeling.cycle_le_order_of_leaf {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) : s.walk.length ≤ s.leaf.state.nextVertex - s.walk.length := by
  let f (i : Fin s.walk.length) := s.leaf.indexLift (s.walk.getVert i)
  have active (i : Fin s.walk.length) : (f i).1.val < s.leaf.state.nextVertex-s.walk.length := by
    have h := s.leaf.indexLift_adj (s.walk.adj_getVert_succ i.isLt)
    exact (s.leaf.active_iff _).mp ⟨_,liftedContactGraph_adj_contactNeighbor s.leaf.indexed.property.1 h⟩
  let g (i : Fin s.walk.length) : Fin (s.leaf.state.nextVertex-s.walk.length) := ⟨(f i).1.val,active i⟩
  have hinj : Function.Injective g := by
    intro i j h
    apply shortest_antipodal_projected_injective s.walk s.shortest
    apply s.leaf.permutation.injective
    have he : (g i).val = (g j).val := congrArg Fin.val h
    exact Fin.ext he
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hinj

end LinePackings
