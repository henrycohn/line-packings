module

public import LinePackings.Geometry.BoundedPeelingLeaves
public import LinePackings.Geometry.Spherical.ProjectiveCornerWeights

/-! # The geometric lower bound on the corner weight in a bounded peeling -/

public section
namespace LinePackings
open scoped Classical

private theorem sum_filtered_weights_eq {α β : Type*} (includeA : α → Bool) (includeB : β → Bool)
    (weightA : α → ℕ) (weightB : β → ℕ) {a : List α} {b : List β}
    (h : List.Forall₂ (fun x y => includeA x = includeB y ∧ weightA x = weightB y) a b) :
    ((a.filter includeA).map weightA).sum = ((b.filter includeB).map weightB).sum := by
  induction h with
  | nil => rfl
  | @cons x y a b hxy htail ih =>
    rw [List.filter_cons,List.filter_cons,hxy.1]
    cases includeB y <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,hxy.2,ih]

/-- The geometric corner-weight test applies exactly on the represented
support, with the weights computed from the stored words. -/
theorem BoundedPeelingLeaf.ten_lt_weight_of_half_lt {N cap : ℕ} {P : LinePacking 3 N} {cycle : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hhalf : 1/2 < coherence P.val) (hstar : StrictContactStars P.val) {v : ℕ}
    (hv : v < leaf.state.nextVertex-cycle) : 10 < Census.cornerWeight cycle leaf.state v := by
  let i : Fin N := ⟨v,by have := leaf.next_vertex_le; omega⟩
  let pull (w : LiftedVertex N) : LiftedVertex N :=
    (leaf.permutation.symm w.1,w.2.xor (leaf.switches (leaf.permutation.symm w.1)))
  have hpull (w : LiftedVertex N) :
      (leaf.permutation (pull w).1,(pull w).2.xor (leaf.switches (pull w).1)) = w := by
    simp only [pull,Equiv.apply_symm_apply,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Prod.eta]
  let u := pull (i,false)
  obtain ⟨j,hj⟩ := (leaf.active_iff i).mpr hv
  obtain ⟨w,_,hw⟩ := exists_positive_lift_neighbor
    (show (projectiveContactGraph leaf.indexed.val).Adj i j from hj)
  have hu : u ∈ (liftedContactGraph P.val).support := by
    refine (SimpleGraph.mem_support _).mpr ⟨pull w,(leaf.lifted_adj_iff u (pull w)).mp ?_⟩
    dsimp only [u]
    rw [hpull,hpull]
    exact hw
  obtain ⟨faces,hcover,hmatch⟩ := leaf.face_representatives
  have hweight := ten_lt_projective_corner_weight P hhalf hstar faces hcover u hu
  let includeWord (word : List ℕ) := (word.map (Census.quotient cycle)).contains v
  let includeFace (x : ContactFaceBase P) := decide (∃ w ∈ contactFaceVertices P x, w.1 = u.1)
  let weightWord (word : List ℕ) := Census.faceCornerWeight word.length
  let weightFace (x : ContactFaceBase P) := Census.faceCornerWeight (contactFaceVertices P x).ncard
  have hrel : List.Forall₂ (fun word x => includeWord word = includeFace x ∧
      weightWord word = weightFace x) leaf.state.faces faces := hmatch.imp (by
    rintro word x ⟨hlen,hcontains⟩
    refine ⟨?_,congrArg Census.faceCornerWeight hlen⟩
    apply Bool.eq_iff_iff.mpr
    simp only [includeWord,includeFace,List.contains_iff_mem,decide_eq_true_eq]
    apply (hcontains i).trans
    constructor
    · rintro ⟨w,hw,he⟩
      exact ⟨w,hw,leaf.permutation.injective (he.trans (leaf.permutation.apply_symm_apply i).symm)⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨w,hw,(congrArg leaf.permutation he).trans (leaf.permutation.apply_symm_apply i)⟩)
  rw [Census.cornerWeight,sum_filtered_weights_eq includeWord includeFace weightWord weightFace hrel]
  exact hweight

end LinePackings
