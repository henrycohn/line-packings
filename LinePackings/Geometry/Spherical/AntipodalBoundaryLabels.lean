module

public import LinePackings.Geometry.Contact.ContactMarkedOrder
import LinePackings.Geometry.Contact.LiftedContactStars

/-! # The two literal boundary sheets and the unique interior lift

The half-turn of the original marked circle identifies both boundary
halves on the original packing labels. An interior projective label has
only one lift in the closed original cut region.
-/

public section

namespace LinePackings

theorem marked_boundary_half_vertices {N k : ℕ} (P : LinePacking 3 N)
    (d : Fin (2*k) → ContactDart P) (Φ : AddCircle ((2*k : ℕ) : ℝ) → UnitSphere (Space 3))
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (hhalf : ∀ y, Φ (y+((k : ℝ) : AddCircle ((2*k : ℕ) : ℝ))) = unitSphereAntipode (Φ y)) :
    ∀ i : Fin k, (d ⟨k+i.val,by omega⟩).fst = liftedAntipode (d ⟨i.val,by omega⟩).fst := by
  intro i
  have hClock : cyclicIntervalPoint (⟨i.val,by omega⟩ : Fin (2*k)) 0+
      ((k : ℝ) : AddCircle ((2*k : ℕ) : ℝ)) = cyclicIntervalPoint (⟨k+i.val,by omega⟩ : Fin (2*k)) 0 := by
    rw [cyclicIntervalPoint_zero,cyclicIntervalPoint_zero,Nat.cast_add,AddCircle.coe_add,add_comm]
  have hPoint : liftedSpherePoint P (d ⟨k+i.val,by omega⟩).fst =
      unitSphereAntipode (liftedSpherePoint P (d ⟨i.val,by omega⟩).fst) := by
    simpa only [hClock,hmark,contactArcParam_zero] using hhalf (cyclicIntervalPoint (⟨i.val,by omega⟩ : Fin (2*k)) 0)
  apply liftedPoint_injective P.property
  exact congrArg Subtype.val (hPoint.trans (liftedSpherePoint_antipode P _).symm)

theorem first_half_labels_injective {N k : ℕ} (β : Fin (2*k) → LiftedVertex N)
    (hβ : Function.Injective β)
    (hhalf : ∀ i : Fin k, β ⟨k+i.val,by omega⟩ = liftedAntipode (β ⟨i.val,by omega⟩)) :
    Function.Injective (fun i : Fin k => (β ⟨i.val,by omega⟩).1) := by
  intro i j hij
  rcases liftedVertex_eq_or_antipode_of_fst_eq hij with heq | hanti
  · exact Fin.ext (congrArg (fun a : Fin (2*k) => a.val) (hβ heq.symm))
  · have hindex := congrArg Fin.val (hβ (hanti.trans (hhalf i).symm))
    change j.val = k+i.val at hindex
    have hj := j.isLt
    omega

theorem boundary_labels_eq_first_half {N k : ℕ} (β : Fin (2*k) → LiftedVertex N)
    (hhalf : ∀ i : Fin k, β ⟨k+i.val,by omega⟩ = liftedAntipode (β ⟨i.val,by omega⟩)) :
    Set.range (fun i => (β i).1) = Set.range (fun i : Fin k => (β ⟨i.val,by omega⟩).1) := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val < k
    · exact ⟨⟨i.val,hi⟩,rfl⟩
    · let j : Fin k := ⟨i.val-k,by omega⟩
      have hIndex : (⟨k+j.val,by omega⟩ : Fin (2*k)) = i := Fin.ext (by dsimp only [j]; omega)
      have h := hhalf j
      rw [hIndex] at h
      exact ⟨j,(congrArg Prod.fst h).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.val,by omega⟩,rfl⟩

theorem marked_first_half_labels_injective {N k : ℕ} (P : LinePacking 3 N) (hk : 0 < k)
    (d : Fin (2*k) → ContactDart P) (Φ : AddCircle ((2*k : ℕ) : ℝ) → UnitSphere (Space 3))
    (hΦ : Topology.IsClosedEmbedding Φ)
    (hmark : ∀ i t, Φ (cyclicIntervalPoint i t) = contactArcParam P (d i) t)
    (hhalf : ∀ y, Φ (y+((k : ℝ) : AddCircle ((2*k : ℕ) : ℝ))) = unitSphereAntipode (Φ y)) :
    Function.Injective (fun i : Fin k => (d ⟨i.val,by omega⟩).fst.1) :=
  first_half_labels_injective (fun i => (d i).fst)
    (contact_marked_curve_incidence P (by omega : 0 < 2*k) d Φ hΦ hmark).2.1
    (marked_boundary_half_vertices P d Φ hmark hhalf)

theorem interior_projective_lift_unique {N : ℕ} (P : LinePacking 3 N)
    (S : Set (UnitSphere (Space 3))) (hAnti : unitSphereAntipode '' S = (closure S)ᶜ)
    (u v : LiftedVertex N) (hu : liftedSpherePoint P u ∈ S)
    (hv : liftedSpherePoint P v ∈ closure S) (hlabel : u.1 = v.1) : u = v := by
  rcases liftedVertex_eq_or_antipode_of_fst_eq hlabel with heq | hanti
  · exact heq.symm
  · have hOutside : unitSphereAntipode (liftedSpherePoint P u) ∈ (closure S)ᶜ := by
      rw [← hAnti]
      exact Set.mem_image_of_mem unitSphereAntipode hu
    rw [hanti,liftedSpherePoint_antipode] at hv
    exact False.elim (hOutside hv)

end LinePackings
