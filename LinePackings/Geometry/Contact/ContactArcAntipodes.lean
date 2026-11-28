module

public import LinePackings.Geometry.Spherical.SphereContactArcs
public import LinePackings.Geometry.SpatialDeterminant

/-! # Literal antipodal transport of complete contact arcs and side determinants

The antipode commutes with dart reversal. It negates the side determinant
when both the dart and sphere point are transported; adding dart reversal
preserves the determinant and hence the positive face side.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactDartAntipode_symm (P : LinePacking 3 N) (e : ContactDart P) :
    contactDartAntipode P e.symm = (contactDartAntipode P e).symm := rfl

theorem antipode_image_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    unitSphereAntipode '' sphereContactArc P e = sphereContactArc P (contactDartAntipode P e) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change -w.val ∈ sphericalSegment (liftedPoint P.val (liftedAntipode e.fst))
      (liftedPoint P.val (liftedAntipode e.snd))
    rw [liftedPoint_antipode,liftedPoint_antipode,sphericalSegment_neg]
    exact ⟨w.val,hw,rfl⟩
  · intro hz
    change z.val ∈ sphericalSegment (liftedPoint P.val (liftedAntipode e.fst))
      (liftedPoint P.val (liftedAntipode e.snd)) at hz
    rw [liftedPoint_antipode,liftedPoint_antipode,sphericalSegment_neg] at hz
    obtain ⟨w,hw,hwz⟩ := hz
    let w' : UnitSphere (Space 3) := ⟨w,mem_sphere_zero_iff_norm.mpr hw.1⟩
    exact ⟨w',hw,Subtype.ext hwz⟩

theorem tripleDet_contactDart_antipode (P : LinePacking 3 N) (e : ContactDart P)
    (z : UnitSphere (Space 3)) :
    tripleDet (liftedPoint P.val (contactDartAntipode P e).fst)
      (liftedPoint P.val (contactDartAntipode P e).snd) (unitSphereAntipode z).val =
      -tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
  change tripleDet (liftedPoint P.val (liftedAntipode e.fst))
    (liftedPoint P.val (liftedAntipode e.snd)) (-z.val) = _
  rw [liftedPoint_antipode,liftedPoint_antipode,tripleDet_neg]

theorem tripleDet_contactDart_antipode_symm (P : LinePacking 3 N) (e : ContactDart P)
    (z : UnitSphere (Space 3)) :
    tripleDet (liftedPoint P.val (contactDartAntipode P e.symm).fst)
      (liftedPoint P.val (contactDartAntipode P e.symm).snd) (unitSphereAntipode z).val =
      tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val := by
  rw [tripleDet_contactDart_antipode]
  change -tripleDet (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) z.val = _
  rw [tripleDet_swap_left,neg_neg]

end LinePackings
