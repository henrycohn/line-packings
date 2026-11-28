module

public import LinePackings.Geometry.Spherical.ProjectiveFaceIncidences
import LinePackings.Geometry.Contact.ContactFaceSideMap
import LinePackings.Geometry.Spherical.AntipodalDiskCharts

/-! # Complete projective face incidence saturates an actual contact star

Every outgoing positive face has a represented antipodal pair. Choosing
the member at one fixed lift gives a surjection onto outgoing darts;
the existing incidence injection gives the reverse cardinal inequality.
-/

public section

namespace LinePackings

open scoped Classical

theorem positive_dart_eq_of_face_pair {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (e f : ContactDart P) (hFst : e.fst = f.fst)
    (hPair : L e = L f ∨ L e = unitSphereAntipode '' L f) : e = f := by
  obtain ⟨x,hx0⟩ := ((hL f (L f)).mp rfl).1
  have hx := hx0.symm
  rcases hPair with heq | hAnti
  · exact (positive_face_darts_bijOn_fst P hc hstar L hL x).2.1 (heq.trans hx) hx hFst
  · have hE : L e = contactFace P (contactFaceBaseAntipode P x) := by
      rw [hAnti,hx,antipode_image_contactFace]
    have hFClosed : liftedSpherePoint P f.fst ∈ closure (contactFace P x) :=
      frontier_subset_closure (((hL f _).mp hx).2.1 (fst_mem_sphereContactArc P f))
    have hEClosed : liftedSpherePoint P e.fst ∈ closure (contactFace P (contactFaceBaseAntipode P x)) :=
      frontier_subset_closure (((hL e _).mp hE).2.1 (fst_mem_sphereContactArc P e))
    rw [hFst] at hEClosed
    exact False.elim (Set.disjoint_left.mp (disjoint_closure_contactFace_antipode P hc hstar x)
      hFClosed hEClosed)

theorem projective_face_incidence_count_eq_neighbors {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (faces : List (ContactFaceBase P))
    (hDistinct : (faces.map (contactFace P)).Nodup)
    (hUnpaired : ∀ x ∈ faces, ∀ y ∈ faces,
      contactFace P x ≠ contactFace P (contactFaceBaseAntipode P y))
    (u : LiftedVertex N)
    (hComplete : ∀ x : ContactFaceBase P, u ∈ contactFaceVertices P x →
      ∃ y ∈ faces, contactFace P y = contactFace P x ∨
        contactFace P y = contactFace P (contactFaceBaseAntipode P x)) :
    faces.countP (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1)) =
      ((liftedContactGraph P.val).neighborSet u).ncard := by
  classical
  obtain ⟨L,hL,_hWeak,_hNeg,_hNegWeak,_hNe,_hRange,_hSides,_hAnti⟩ :=
    exists_contactFace_side_map P hc hstar
  let incident := faces.filter (fun x => decide (∃ v ∈ contactFaceVertices P x, v.1 = u.1))
  have hDart (i : Fin incident.length) : ∃ e : ContactDart P, e.fst = u ∧
      (L e = contactFace P incident[i.val] ∨
        L e = contactFace P (contactFaceBaseAntipode P incident[i.val])) := by
    have h := List.mem_filter.mp (List.getElem_mem i.isLt : incident[i.val] ∈ incident)
    exact exists_positive_dart_of_projective_face_vertex P hc hstar L hL incident[i.val] u
      (of_decide_eq_true h.2)
  choose chosen hFst hFace using hDart
  let dart (i : Fin incident.length) : OutgoingContactDart P u := ⟨chosen i,hFst i⟩
  have hDouble (C : Set (UnitSphere (Space 3))) :
      unitSphereAntipode '' (unitSphereAntipode '' C) = C := by
    rw [Set.image_image]
    have hid : (fun z : UnitSphere (Space 3) => unitSphereAntipode (unitSphereAntipode z)) = id :=
      funext unitSphereAntipode_involutive
    rw [hid,Set.image_id]
  have hSurj : Function.Surjective dart := by
    intro f
    obtain ⟨x,hx0⟩ := ((hL f.val (L f.val)).mp rfl).1
    have hx := hx0.symm
    have hu : u ∈ contactFaceVertices P x := by
      apply (mem_contactFaceVertices P x u).mpr
      rw [← f.property]
      exact ((hL f.val _).mp hx).2.1 (fst_mem_sphereContactArc P f.val)
    obtain ⟨y,hy,hPair⟩ := hComplete x hu
    have hYIncident : ∃ v ∈ contactFaceVertices P y, v.1 = u.1 := by
      rcases hPair with h | h
      · refine ⟨u,?_,rfl⟩
        rw [mem_contactFaceVertices,h]
        exact (mem_contactFaceVertices P x u).mp hu
      · refine ⟨liftedAntipode u,?_,rfl⟩
        rw [mem_contactFaceVertices,h]
        exact (mem_contactFaceVertices P (contactFaceBaseAntipode P x) _).mp
          ((liftedAntipode_mem_contactFaceVertices_iff P x u).mpr hu)
    have hyIncident : y ∈ incident := List.mem_filter.mpr ⟨hy,decide_eq_true hYIncident⟩
    obtain ⟨i,hi,hiy⟩ := List.mem_iff_getElem.mp hyIncident
    let j : Fin incident.length := ⟨i,hi⟩
    have hiy' : incident[j.val] = y := hiy
    have hChosen : L (dart j).val = contactFace P y ∨
        L (dart j).val = contactFace P (contactFaceBaseAntipode P y) := by
      simpa only [dart,hiy'] using hFace j
    have hYPair : contactFace P y = L f.val ∨ contactFace P y = unitSphereAntipode '' L f.val := by
      rcases hPair with h | h
      · exact Or.inl (h.trans hx.symm)
      · exact Or.inr (by rw [h,← antipode_image_contactFace,← hx])
    have hLabelPair : L (dart j).val = L f.val ∨
        L (dart j).val = unitSphereAntipode '' L f.val := by
      rcases hChosen with h | h
      · rcases hYPair with hy | hy
        · exact Or.inl (h.trans hy)
        · exact Or.inr (h.trans hy)
      · rw [← antipode_image_contactFace] at h
        rcases hYPair with hy | hy
        · exact Or.inr (h.trans (congrArg (fun C => unitSphereAntipode '' C) hy))
        · exact Or.inl (h.trans ((congrArg (fun C => unitSphereAntipode '' C) hy).trans (hDouble _)))
    refine ⟨j,Subtype.ext ?_⟩
    exact positive_dart_eq_of_face_pair P hc hstar L hL (dart j).val f.val
      ((dart j).property.trans f.property.symm) hLabelPair
  let toNeighbors : OutgoingContactDart P u ≃ (liftedContactGraph P.val).neighborSet u := {
    toFun e := ⟨e.val.snd,by
      show (liftedContactGraph P.val).Adj u e.val.snd
      simpa only [e.property] using e.val.adj⟩
    invFun w := ⟨⟨(u,w.val),w.property⟩,rfl⟩
    left_inv e := by
      apply Subtype.ext
      apply SimpleGraph.Dart.ext
      exact Prod.ext e.property.symm rfl
    right_inv _ := rfl }
  have hCard : Nat.card (OutgoingContactDart P u) = ((liftedContactGraph P.val).neighborSet u).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr toNeighbors
  have hLower := Nat.card_le_card_of_surjective dart hSurj
  rw [hCard,Nat.card_fin] at hLower
  apply Nat.le_antisymm (projective_face_incidence_count_le_neighbors P hc hstar faces hDistinct hUnpaired u)
  simpa only [List.countP_eq_length_filter] using hLower

end LinePackings
