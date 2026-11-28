module

public import LinePackings.Geometry.Contact.ContactBoundaryTrace

/-! # Actual boundary clocks identify the same lifted vertices

Clock equality gives literal vertex equality using the original packing,
and the complete old-visit test is exactly boundary-vertex membership.
-/

public section

namespace LinePackings

theorem contact_dart_fst_eq_of_marked_clock {N n m : ℕ} (P : LinePacking 3 N)
    (f : Fin n → ContactDart P) (d : Fin m → ContactDart P)
    (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (G : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hF : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hG : ∀ j t, G (cyclicIntervalPoint j t) = contactArcParam P (d j) t)
    (i : Fin n) (j : Fin m) (hClock : F (cyclicIntervalPoint i 0) = G (cyclicIntervalPoint j 0)) :
    (f i).fst = (d j).fst := by
  have hFPoint := (hF i 0).trans (contactArcParam_zero P (f i))
  have hGPoint := (hG j 0).trans (contactArcParam_zero P (d j))
  have hPoint := hFPoint.symm.trans (hClock.trans hGPoint)
  exact liftedPoint_injective P.property (congrArg Subtype.val hPoint)

theorem boundary_vertex_iff_old_visit {N n m q : ℕ} (P : LinePacking 3 N) (hm : 0 < m)
    (f : Fin n → ContactDart P) (d : Fin m → ContactDart P)
    (hHead : ∀ j, (d j).snd = (d (finRotate m j)).fst)
    (F : AddCircle (n : ℝ) → UnitSphere (Space 3))
    (G : AddCircle (m : ℝ) → UnitSphere (Space 3))
    (hF : ∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (f i) t)
    (hG : ∀ j t, G (cyclicIntervalPoint j t) = contactArcParam P (d j) t)
    (s : Fin q → Fin n)
    (hOld : ∀ i : Fin n, F (cyclicIntervalPoint i 0) ∈ Set.range G ↔ ∃ j, s j = i)
    (i : Fin n) : (f i).fst ∈ Set.range (fun j => (d j).fst) ↔ ∃ j, s j = i := by
  change (∃ j, (d j).fst = (f i).fst) ↔ _
  rw [← liftedSpherePoint_mem_marked_curve_iff P hm d hHead G hG]
  rw [← (hF i 0).trans (contactArcParam_zero P (f i))]
  exact hOld i

end LinePackings
