module

public import LinePackings.Geometry.Contact.ContactFaceSideUniqueness
public import LinePackings.Geometry.Contact.OrientedContactFaceTransport
public import LinePackings.Geometry.Contact.ContactFaceBoundaryTrace

/-! # All actual oriented edge sides in one complete face assignment

The positive face is characterized intrinsically on the full dart carrier.
Every actual face occurs, reversal selects the different negative side,
and the antipode of the reversed dart selects the antipodal positive face.
The function remains existential theorem data.
-/

public section

namespace LinePackings

theorem exists_contactFace_side_map {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    ∃ L : ContactDart P → Set (UnitSphere (Space 3)),
      (∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔ C ∈ Set.range (contactFace P) ∧
        sphereContactArc P e ⊆ frontier C ∧
        ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
      (∀ e : ContactDart P, ∀ z ∈ closure (L e), 0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
      (∀ e : ContactDart P, ∀ z ∈ L e.symm, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0) ∧
      (∀ e : ContactDart P, ∀ z ∈ closure (L e.symm), tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val ≤ 0) ∧
      (∀ e : ContactDart P, L e ≠ L e.symm) ∧ Set.range L = Set.range (contactFace P) ∧
      (∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), C ∈ Set.range (contactFace P) →
        (sphereContactArc P e ⊆ frontier C ↔ C = L e ∨ C = L e.symm)) ∧
      ∀ e : ContactDart P, unitSphereAntipode '' L e = L (contactDartAntipode P e.symm) := by
  classical
  choose L hL hunique using existsUnique_positive_contactFace P hc hstar
  have hchar (e : ContactDart P) (C : Set (UnitSphere (Space 3))) :
      L e = C ↔ C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
        ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
    constructor
    · rintro rfl
      exact hL e
    · intro hC
      exact (hunique e C hC).symm
  have hweak (e : ContactDart P) :
      ∀ z ∈ closure (L e), 0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
    obtain ⟨x,hx⟩ := (hL e).1
    have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) := by
      rw [hx]
      exact (hL e).2.1
    rcases contactFace_side_sign_dichotomy P hc hstar x e hArc with h | h
    · simpa only [hx] using h.2
    · exact False.elim (lt_asymm ((hL e).2.2 x.val (hx ▸ contactFace_self_mem P x))
        (h.1 x.val (contactFace_self_mem P x)))
  have hnegative (e : ContactDart P) :
      ∀ z ∈ L e.symm, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0 := by
    intro z hz
    have h := (hL e.symm).2.2 z hz
    change 0 < tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val at h
    rw [tripleDet_swap_left] at h
    exact neg_pos.mp h
  have hnegativeWeak (e : ContactDart P) :
      ∀ z ∈ closure (L e.symm), tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val ≤ 0 := by
    intro z hz
    have h := hweak e.symm z hz
    change 0 ≤ tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val at h
    rw [tripleDet_swap_left] at h
    exact neg_nonneg.mp h
  have hinc (e : ContactDart P) (C : Set (UnitSphere (Space 3)))
      (hC : C ∈ Set.range (contactFace P)) :
      sphereContactArc P e ⊆ frontier C ↔ C = L e ∨ C = L e.symm := by
    obtain ⟨x,rfl⟩ := hC
    constructor
    · intro hArc
      rcases contactFace_side_sign_dichotomy P hc hstar x e hArc with h | h
      · exact Or.inl ((hchar e _).mpr ⟨⟨x,rfl⟩,hArc,h.1⟩).symm
      · apply Or.inr
        apply Eq.symm
        apply (hchar e.symm _).mpr
        refine ⟨⟨x,rfl⟩,?_,?_⟩
        · simpa only [sphereContactArc_symm] using hArc
        · intro z hz
          change 0 < tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val
          rw [tripleDet_swap_left]
          exact neg_pos.mpr (h.1 z hz)
    · rintro (heq | heq)
      · rw [heq]
        exact (hL e).2.1
      · rw [heq]
        simpa only [sphereContactArc_symm] using (hL e.symm).2.1
  refine ⟨L,hchar,hweak,hnegative,hnegativeWeak,?_,?_,hinc,?_⟩
  · intro e heq
    obtain ⟨x,hx⟩ := (hL e).1
    have hz : x.val ∈ L e := hx ▸ contactFace_self_mem P x
    exact lt_asymm ((hL e).2.2 x.val hz) (hnegative e x.val (heq ▸ hz))
  · apply Set.Subset.antisymm
    · rintro _ ⟨e,rfl⟩
      exact (hL e).1
    · rintro _ ⟨x,rfl⟩
      obtain ⟨u,hu⟩ := contactFaceVertices_nonempty P hc hstar x
      obtain ⟨e,_,_,_,_,_,hArc,_,_⟩ := exists_two_contactFace_boundary_darts P hc hstar x u hu
      rcases (hinc e.val (contactFace P x) ⟨x,rfl⟩).mp hArc with heq | heq
      · exact ⟨e.val,heq.symm⟩
      · exact ⟨e.val.symm,heq.symm⟩
  · intro e
    obtain ⟨x,hx⟩ := (hL e).1
    have hArc : sphereContactArc P e ⊆ frontier (contactFace P x) := by
      rw [hx]
      exact (hL e).2.1
    have hpos : ∀ z ∈ contactFace P x,
        0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
      rw [hx]
      exact (hL e).2.2
    have h := contactFace_positive_side_antipode_symm P x e hArc hpos
    rw [← hx,antipode_image_contactFace]
    exact ((hchar _ _).mpr ⟨⟨contactFaceBaseAntipode P x,rfl⟩,h.1,h.2⟩).symm

end LinePackings
