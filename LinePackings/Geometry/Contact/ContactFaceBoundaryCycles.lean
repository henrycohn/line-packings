module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryConnected
public import LinePackings.Geometry.Contact.ContactFaceBoundaryProjection
public import LinePackings.Geometry.CompleteGraphCycles

/-! # One complete actual boundary cycle with its full geometric trace

The returned vertex family is the getVert family of the same actual cycle.
It retains every boundary vertex and every boundary contact edge, the
closing edge, the whole sphere frontier, and injective projective labels.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_contactFaceBoundaryGraph_cycle (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ u : contactFaceVertices P x, ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
      p.IsCycle ∧ p.toSubgraph.verts = Set.univ ∧
      ∀ a b : contactFaceVertices P x, p.toSubgraph.Adj a b ↔ (contactFaceBoundaryGraph P x).Adj a b := by
  let : Finite (contactFaceVertices P x) := (contactFaceVertices_finite P x).to_subtype
  exact exists_complete_cycle_of_degree_two (contactFaceBoundaryGraph P x)
    (contactFaceBoundaryGraph_connected P hc hstar x) (contactFaceBoundaryGraph_neighborSet_ncard P hc hstar x)

theorem exists_contactFace_boundary_cycle (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ u : contactFaceVertices P x, ∃ p : (contactFaceBoundaryGraph P x).Walk u u,
      p.IsCycle ∧ 3 ≤ p.length ∧ p.length ≤ N ∧ p.length = (contactFaceVertices P x).ncard ∧
      ∃ v : Fin p.length → LiftedVertex N,
        (∀ i, v i = (p.getVert i.val).val) ∧ Function.Injective v ∧
        Set.range v = contactFaceVertices P x ∧ Function.Injective (fun i => (v i).1) ∧
        (∀ i, (liftedContactGraph P.val).Adj (v i) (v (finRotate p.length i))) ∧
        frontier (contactFace P x) = ⋃ i,
          {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment (liftedPoint P.val (v i))
            (liftedPoint P.val (v (finRotate p.length i)))} ∧
        ∀ a ∈ contactFaceVertices P x, ∀ b ∈ contactFaceVertices P x,
          (liftedContactGraph P.val).Adj a b ↔ ∃ i,
            (v i = a ∧ v (finRotate p.length i) = b) ∨ (v i = b ∧ v (finRotate p.length i) = a) := by
  obtain ⟨u,p,hp,hverts,hedges⟩ := exists_contactFaceBoundaryGraph_cycle P hc hstar x
  obtain ⟨hw,hstep,hlookup⟩ := complete_cycle_getVert_properties p hp hverts hedges
  let w : Fin p.length → contactFaceVertices P x := fun i => p.getVert i.val
  let v : Fin p.length → LiftedVertex N := fun i => (w i).val
  change Function.Bijective w at hw
  change (∀ i, (contactFaceBoundaryGraph P x).Adj (w i) (w (finRotate p.length i))) at hstep
  change (∀ a b : contactFaceVertices P x, (contactFaceBoundaryGraph P x).Adj a b ↔
    ∃ i, (w i = a ∧ w (finRotate p.length i) = b) ∨ (w i = b ∧ w (finRotate p.length i) = a)) at hlookup
  have hinj : Function.Injective v := fun i j h => hw.1 (Subtype.ext h)
  have hrange : Set.range v = contactFaceVertices P x := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact (w i).property
    · intro ha
      obtain ⟨i,hi⟩ := hw.2 ⟨a,ha⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have hproj : Function.Injective (fun i => (v i).1) :=
    fun i j h => hw.1 (contactFaceVertices_label_injective P hc hstar x h)
  have hlength : p.length ≤ N := by
    have h := Nat.card_le_card_of_injective (fun i : Fin p.length => (v i).1) hproj
    simpa only [Nat.card_fin] using h
  have hcard : p.length = (contactFaceVertices P x).ncard := by
    have h := Nat.card_congr (Equiv.ofBijective w hw)
    simpa only [Nat.card_fin,Nat.card_coe_set_eq] using h
  refine ⟨u,p,hp,hp.three_le_length,hlength,hcard,v,(fun _ => rfl),hinj,hrange,hproj,hstep,?_,?_⟩
  · rw [← contactFaceBoundaryTrace_eq_frontier P hc hstar x]
    ext z
    constructor
    · rintro ⟨a,b,hab,hz⟩
      obtain ⟨i,h | h⟩ := (hlookup a b).mp hab
      · apply Set.mem_iUnion.mpr
        refine ⟨i,?_⟩
        change z.val ∈ sphericalSegment (liftedPoint P.val (w i).val) (liftedPoint P.val (w (finRotate p.length i)).val)
        rwa [h.1,h.2]
      · apply Set.mem_iUnion.mpr
        refine ⟨i,?_⟩
        change z.val ∈ sphericalSegment (liftedPoint P.val (w i).val) (liftedPoint P.val (w (finRotate p.length i)).val)
        rw [h.1,h.2,sphericalSegment_comm]
        exact hz
    · intro hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact ⟨w i,w (finRotate p.length i),hstep i,hi⟩
  · intro a ha b hb
    constructor
    · intro hab
      have hab' : (contactFaceBoundaryGraph P x).Adj ⟨a,ha⟩ ⟨b,hb⟩ := hab
      obtain ⟨i,h | h⟩ := (hlookup ⟨a,ha⟩ ⟨b,hb⟩).mp hab'
      · exact ⟨i,Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
      · exact ⟨i,Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩⟩
    · rintro ⟨i,h | h⟩
      · exact h.1 ▸ h.2 ▸ hstep i
      · exact h.2 ▸ h.1 ▸ (hstep i).symm

end LinePackings
