module

public import LinePackings.Geometry.Contact.OrientedContactFaceSides

/-! # Intrinsic positive and negative actual face sets of each contact dart

The side conditions distinguish whole face sets, not their nonunique base
points. A genuine nonendpoint supplies complete incidence; nonempty actual
faces exclude simultaneous positive and negative signs.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_sphereContactArc_nonendpoint (P : LinePacking 3 N) (e : ContactDart P) :
    ∃ z ∈ sphereContactArc P e,
      z.val ≠ liftedPoint P.val e.fst ∧ z.val ≠ liftedPoint P.val e.snd := by
  have hlo : -1 < inner ℝ (liftedSpherePoint P e.fst).val (liftedSpherePoint P e.snd).val := by
    change -1 < inner ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)
    rw [e.adj.2]
    exact lt_of_lt_of_le (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)) (coherence_nonneg P.val)
  have hhi : inner ℝ (liftedSpherePoint P e.fst).val (liftedSpherePoint P e.snd).val < 1 := by
    change inner ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) < 1
    rw [e.adj.2]
    exact P.property.coherence_lt_one
  obtain ⟨z,_,hz,hzp,hzq⟩ := exists_sphereArc_nonendpoint_in_nhds
    (liftedSpherePoint P e.fst) (liftedSpherePoint P e.snd) hlo hhi (W := Set.univ) Filter.univ_mem
  exact ⟨z,hz,hzp,hzq⟩

theorem contactFace_side_sign_dichotomy (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (e : ContactDart P) (hArc : sphereContactArc P e ⊆ frontier (contactFace P x)) :
    ((∀ z ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∧
      ∀ z ∈ closure (contactFace P x), 0 ≤ tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) ∨
    ((∀ z ∈ contactFace P x, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0) ∧
      ∀ z ∈ closure (contactFace P x), tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val ≤ 0) := by
  obtain ⟨a,b,_,_,_,hpos,hweak,hneg,hweakneg,hinc⟩ := exists_oriented_contactFace_sides P hc hstar e
  obtain ⟨z,hz,hzp,hzq⟩ := exists_sphereContactArc_nonendpoint P e
  rcases (hinc z hz hzp hzq x).mp (hArc hz).1 with heq | heq
  · rw [heq]
    exact Or.inl ⟨hpos,hweak⟩
  · rw [heq]
    exact Or.inr ⟨hneg,hweakneg⟩

theorem contactFaces_eq_of_positive_side (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P)
    (x y : ContactFaceBase P)
    (hArcX : sphereContactArc P e ⊆ frontier (contactFace P x))
    (hArcY : sphereContactArc P e ⊆ frontier (contactFace P y))
    (hposX : ∀ z ∈ contactFace P x, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
    (hposY : ∀ z ∈ contactFace P y, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) :
    contactFace P x = contactFace P y := by
  obtain ⟨a,b,_,_,_,_,_,hneg,_,hinc⟩ := exists_oriented_contactFace_sides P hc hstar e
  obtain ⟨z,hz,hzp,hzq⟩ := exists_sphereContactArc_nonendpoint P e
  have hmatch (w : ContactFaceBase P)
      (hArc : sphereContactArc P e ⊆ frontier (contactFace P w))
      (hpos : ∀ t ∈ contactFace P w, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) t.val) :
      contactFace P w = contactFace P a := by
    rcases (hinc z hz hzp hzq w).mp (hArc hz).1 with heq | heq
    · exact heq
    · exact False.elim (lt_asymm (hpos w.val (contactFace_self_mem P w))
        (hneg w.val (heq ▸ contactFace_self_mem P w)))
  exact (hmatch x hArcX hposX).trans (hmatch y hArcY hposY).symm

theorem existsUnique_positive_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃! C : Set (UnitSphere (Space 3)), C ∈ Set.range (contactFace P) ∧
      sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
  obtain ⟨x,_,_,hArc,_,hpos,_,_,_,_⟩ := exists_oriented_contactFace_sides P hc hstar e
  refine ⟨contactFace P x,⟨⟨x,rfl⟩,hArc,hpos⟩,?_⟩
  rintro _ ⟨⟨y,rfl⟩,hArcY,hposY⟩
  exact contactFaces_eq_of_positive_side P hc hstar e y x hArcY hArc hposY hpos

theorem existsUnique_negative_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃! C : Set (UnitSphere (Space 3)), C ∈ Set.range (contactFace P) ∧
      sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0 := by
  obtain ⟨C,hC,hunique⟩ := existsUnique_positive_contactFace P hc hstar e.symm
  have hneg : ∀ z ∈ C, tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val < 0 := by
    intro z hz
    have h := hC.2.2 z hz
    change 0 < tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val at h
    rw [tripleDet_swap_left] at h
    exact neg_pos.mp h
  refine ⟨C,⟨hC.1,?_,hneg⟩,?_⟩
  · simpa only [sphereContactArc_symm] using hC.2.1
  · rintro D ⟨hD,hArc,hnegative⟩
    apply hunique D
    refine ⟨hD,?_,?_⟩
    · simpa only [sphereContactArc_symm] using hArc
    · intro z hz
      change 0 < tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val
      rw [tripleDet_swap_left]
      exact neg_pos.mpr (hnegative z hz)

end LinePackings
