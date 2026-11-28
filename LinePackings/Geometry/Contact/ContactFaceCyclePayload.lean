module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryCycles

/-! # The complete rich payload of a supplied actual boundary cycle

All geometric coverage and projective bounds are attached to this SAME
walk and its own getVert family. The actual orbit constructor supplies
these conditional completeness inputs without choosing a second cycle.
-/

public section

namespace LinePackings

theorem contactFace_cycle_payload {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {u : contactFaceVertices P x} (p : (contactFaceBoundaryGraph P x).Walk u u)
    (hp : p.IsCycle) (hverts : p.toSubgraph.verts = Set.univ)
    (hedges : ∀ a b : contactFaceVertices P x, p.toSubgraph.Adj a b ↔ (contactFaceBoundaryGraph P x).Adj a b) :
    3 ≤ p.length ∧ p.length ≤ N ∧ p.length = (contactFaceVertices P x).ncard ∧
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
  refine ⟨hp.three_le_length,hlength,hcard,v,(fun _ => rfl),hinj,hrange,hproj,hstep,?_,?_⟩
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
