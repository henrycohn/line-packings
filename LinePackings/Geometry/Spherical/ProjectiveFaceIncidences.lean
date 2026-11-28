module

public import LinePackings.Geometry.PositiveFaceDarts
public import LinePackings.Geometry.Contact.ContactFaceBoundaryAntipode
public import LinePackings.Geometry.Contact.ContactDegree
import LinePackings.Geometry.Contact.ContactFaceSideMap
import Mathlib.Data.List.OfFn

/-! # Projective face incidences inject into one actual contact star

Choose the member of each antipodal face pair incident to a fixed lift.
Its positive outgoing dart gives a distinct actual neighbor. Distinct
faces on one side of the initial cut cannot represent the same pair.
-/

public section

namespace LinePackings

open scoped Classical

theorem exists_positive_dart_of_projective_face_vertex {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (x : ContactFaceBase P) (u : LiftedVertex N)
    (hu : ∃ v ∈ contactFaceVertices P x, v.1 = u.1) :
    ∃ e : ContactDart P, e.fst = u ∧
      (L e = contactFace P x ∨ L e = contactFace P (contactFaceBaseAntipode P x)) := by
  obtain ⟨v,hv,hvu⟩ := hu
  rcases liftedVertex_eq_or_antipode_of_fst_eq hvu with h | h
  · obtain ⟨e,he,_⟩ := existsUnique_positive_face_dart_at_vertex P hc hstar L hL x u (h ▸ hv)
    exact ⟨e,he.1,Or.inl he.2⟩
  · have huAnti : u ∈ contactFaceVertices P (contactFaceBaseAntipode P x) := by
      rw [h]
      exact (liftedAntipode_mem_contactFaceVertices_iff P x v).mpr hv
    obtain ⟨e,he,_⟩ := existsUnique_positive_face_dart_at_vertex P hc hstar L hL
      (contactFaceBaseAntipode P x) u huAnti
    exact ⟨e,he.1,Or.inr he.2⟩

theorem exists_projective_face_neighbor_map {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (faces : List (ContactFaceBase P))
    (hDistinct : (faces.map (contactFace P)).Nodup)
    (hUnpaired : ∀ x ∈ faces, ∀ y ∈ faces,
      contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y))
    (u : LiftedVertex N) :
    let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
    ∃ other : Fin incident.length → LiftedVertex N, Function.Injective other ∧
      ∀ i, (liftedContactGraph P.val).Adj u (other i) := by
  classical
  obtain ⟨L,hL,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,_hSides,_hAnti⟩ :=
    exists_contactFace_side_map P hc hstar
  let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
  have hIncident (i : Fin incident.length) :
      incident[i.val] ∈ faces ∧ ∃ v ∈ contactFaceVertices P incident[i.val], v.1 = u.1 := by
    have h := List.mem_filter.mp (List.getElem_mem i.isLt : incident[i.val] ∈ incident)
    exact ⟨h.1,of_decide_eq_true h.2⟩
  have hDart (i : Fin incident.length) : ∃ e : ContactDart P, e.fst = u ∧
      (L e = contactFace P incident[i.val] ∨
        L e = contactFace P (contactFaceBaseAntipode P incident[i.val])) :=
    exists_positive_dart_of_projective_face_vertex P hc hstar L hL incident[i.val] u (hIncident i).2
  choose dart hFst hFace using hDart
  have hFaceInjective : Function.Injective (fun i : Fin incident.length => contactFace P incident[i.val]) := by
    apply List.nodup_ofFn.mp
    rw [List.ofFn_getElem_eq_map incident (contactFace P)]
    exact hDistinct.sublist (List.filter_sublist.map _)
  refine ⟨fun i => (dart i).snd,?_,fun i => by simpa only [hFst i] using (dart i).adj⟩
  intro i j hij
  have hDarts : dart i = dart j :=
    SimpleGraph.Dart.ext _ _ (Prod.ext ((hFst i).trans (hFst j).symm) hij)
  have hLabels : L (dart i) = L (dart j) := congrArg L hDarts
  rcases hFace i with hi | hi <;> rcases hFace j with hj | hj
  · exact hFaceInjective (hi.symm.trans (hLabels.trans hj))
  · exact False.elim (hUnpaired _ (hIncident i).1 _ (hIncident j).1
      (hi.symm.trans (hLabels.trans hj)))
  · exact False.elim (hUnpaired _ (hIncident j).1 _ (hIncident i).1
      (hj.symm.trans (hLabels.symm.trans hi)))
  · apply hFaceInjective
    have h := congrArg (fun C => unitSphereAntipode '' C) (hi.symm.trans (hLabels.trans hj))
    simp only [antipode_image_contactFace] at h
    rw [contactFaceBaseAntipode_involutive P incident[i.val],
      contactFaceBaseAntipode_involutive P incident[j.val]] at h
    exact h

theorem projective_face_incidence_count_le_neighbors {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (faces : List (ContactFaceBase P))
    (hDistinct : (faces.map (contactFace P)).Nodup)
    (hUnpaired : ∀ x ∈ faces, ∀ y ∈ faces,
      contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y))
    (u : LiftedVertex N) :
    faces.countP (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1)) ≤
      ((liftedContactGraph P.val).neighborSet u).ncard := by
  classical
  let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
  obtain ⟨other,hInj,hAdj⟩ := exists_projective_face_neighbor_map P hc hstar faces hDistinct hUnpaired u
  let f : Fin incident.length → (liftedContactGraph P.val).neighborSet u := fun i => ⟨other i,hAdj i⟩
  have hf : Function.Injective f := fun i j h => hInj (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_fin,Nat.card_coe_set_eq,List.countP_eq_length_filter] using h

theorem projective_face_incidence_count_le_five {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (S : Set (UnitSphere (Space 3)))
    (hAnti : ∀ z ∈ S, unitSphereAntipode z ∉ S)
    (faces : List (ContactFaceBase P))
    (hDistinct : (faces.map (contactFace P)).Nodup)
    (hSub : ∀ x ∈ faces, contactFace P x ⊆ S) (u : LiftedVertex N) :
    faces.countP (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1)) ≤ 5 := by
  have hUnpaired : ∀ x ∈ faces, ∀ y ∈ faces,
      contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y) := by
    intro x hx y hy heq
    have hz := hSub y hy (contactFace_self_mem P y)
    apply hAnti y.val hz
    apply hSub x hx
    rw [heq,← antipode_image_contactFace]
    exact Set.mem_image_of_mem unitSphereAntipode (contactFace_self_mem P y)
  exact (projective_face_incidence_count_le_neighbors P hc hstar faces hDistinct hUnpaired u).trans
    (ncard_lifted_contact_neighbors_le_five P.property.1 P.property.coherence_lt_one u)

end LinePackings
