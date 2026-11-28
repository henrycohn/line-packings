module

public import LinePackings.Geometry.InvolutionQuotients
public import LinePackings.Geometry.Spherical.AntipodalDiskCharts
public import LinePackings.Geometry.Contact.ContactArcParameters

/-! # The literal sphere modulo antipodes and all original packing labels

This is the topological two-point quotient of the unit sphere. Its point
fibers are exactly equal or antipodal unit vectors. No identification with a
separately named algebraic projectivization topology is assumed.
-/

@[expose] public section

namespace LinePackings

abbrev SphereAntipodalQuotient (E : Type*) [NormedAddCommGroup E] :=
  Quotient (involutionSetoid (unitSphereAntipode (E := E)) unitSphereAntipode_involutive)

noncomputable def sphereAntipodalMk {E : Type*} [NormedAddCommGroup E] (z : UnitSphere E) :
    SphereAntipodalQuotient E := Quotient.mk _ z

theorem sphereAntipodalMk_eq_iff {E : Type*} [NormedAddCommGroup E] (z w : UnitSphere E) :
    sphereAntipodalMk z = sphereAntipodalMk w ↔ z = w ∨ unitSphereAntipode z = w :=
  involutionQuotient_eq_iff unitSphereAntipode unitSphereAntipode_involutive z w

theorem sphereAntipodalMk_surjective {E : Type*} [NormedAddCommGroup E] :
    Function.Surjective (sphereAntipodalMk (E := E)) := Quotient.mk_surjective

theorem sphereAntipodalMk_antipode {E : Type*} [NormedAddCommGroup E] (z : UnitSphere E) :
    sphereAntipodalMk (unitSphereAntipode z) = sphereAntipodalMk z :=
  ((sphereAntipodalMk_eq_iff z (unitSphereAntipode z)).mpr (Or.inr rfl)).symm

theorem sphereAntipodalMk_image_antipode {E : Type*} [NormedAddCommGroup E]
    (C : Set (UnitSphere E)) :
    sphereAntipodalMk '' (unitSphereAntipode '' C) = sphereAntipodalMk '' C := by
  rw [Set.image_image]
  have h : (fun z : UnitSphere E => sphereAntipodalMk (unitSphereAntipode z)) = sphereAntipodalMk :=
    funext sphereAntipodalMk_antipode
  rw [h]

theorem continuous_sphereAntipodalMk {E : Type*} [NormedAddCommGroup E] :
    Continuous (sphereAntipodalMk (E := E)) := continuous_quotient_mk'

theorem isOpenQuotientMap_sphereAntipodalMk {E : Type*} [NormedAddCommGroup E] :
    IsOpenQuotientMap (sphereAntipodalMk (E := E)) :=
  isOpenQuotientMap_involutionQuotient unitSphereAntipode unitSphereAntipode_involutive

instance sphereAntipodalQuotientT2Space {E : Type*} [NormedAddCommGroup E] :
    T2Space (SphereAntipodalQuotient E) :=
  involutionQuotient_t2Space unitSphereAntipode unitSphereAntipode_involutive

theorem sphereAntipodalMk_liftedPoint_eq_iff {N : ℕ} (P : LinePacking 3 N)
    (u v : LiftedVertex N) :
    sphereAntipodalMk (liftedSpherePoint P u) = sphereAntipodalMk (liftedSpherePoint P v) ↔
      u.1 = v.1 := by
  rw [sphereAntipodalMk_eq_iff]
  constructor
  · rintro (h | h)
    · exact congrArg Prod.fst (liftedPoint_injective P.property (congrArg Subtype.val h))
    · have huv : liftedAntipode u = v := liftedPoint_injective P.property
        (congrArg Subtype.val ((liftedSpherePoint_antipode P u).trans h))
      have hfst := congrArg (fun w : LiftedVertex N => w.1) huv
      exact hfst
  · intro h
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    change i = j at h
    subst j
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr (liftedSpherePoint_antipode P (i,false)).symm
    · exact Or.inr (liftedSpherePoint_antipode P (i,true)).symm
    · exact Or.inl rfl

theorem sphereAntipodalMk_positive_lifts_injective {N : ℕ} (P : LinePacking 3 N) :
    Function.Injective (fun i : Fin N => sphereAntipodalMk (liftedSpherePoint P (i,false))) :=
  fun _ _ h => (sphereAntipodalMk_liftedPoint_eq_iff P _ _).mp h

theorem sphereAntipodalMk_contactArcParam_eq_iff {N : ℕ} (P : LinePacking 3 N)
    (e f : ContactDart P) (s t : unitInterval) :
    sphereAntipodalMk (contactArcParam P e s) = sphereAntipodalMk (contactArcParam P f t) ↔
      contactArcParam P e s = contactArcParam P f t ∨
        contactArcParam P (contactDartAntipode P e) s = contactArcParam P f t := by
  rw [sphereAntipodalMk_eq_iff,contactArcParam_antipode]

end LinePackings
