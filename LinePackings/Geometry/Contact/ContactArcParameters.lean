module

public import LinePackings.Geometry.Spherical.SphereContactArcs
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! # Shared parameters for every complete actual contact edge

The parameter is the normalized affine chord on the entire closed unit
interval. Its sphere-valued formula is independent of the incident face.
Reversal replaces t by 1-t, and the packing antipode acts pointwise.
-/

public section

namespace LinePackings

variable {N : ℕ}

/-- The literal normalized chord of an actual dart, with its unit-sphere value. -/
@[expose] noncomputable def contactArcParam (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) : UnitSphere (Space 3) :=
  ⟨sphericalArc (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) t,
    mem_sphere_zero_iff_norm.mpr (norm_sphericalArc
      (norm_liftedPoint P.property.1 e.fst) (norm_liftedPoint P.property.1 e.snd)
      (by rw [e.adj.2]; linarith only [coherence_nonneg P.val]) t)⟩

theorem contactArcParam_val (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    (contactArcParam P e t).val =
      sphericalArc (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) t := rfl

theorem contactArcParam_zero (P : LinePacking 3 N) (e : ContactDart P) :
    contactArcParam P e 0 = liftedSpherePoint P e.fst := by
  apply Subtype.ext
  exact sphericalArc_zero (norm_liftedPoint P.property.1 e.fst)

theorem contactArcParam_one (P : LinePacking 3 N) (e : ContactDart P) :
    contactArcParam P e 1 = liftedSpherePoint P e.snd := by
  apply Subtype.ext
  exact sphericalArc_one (norm_liftedPoint P.property.1 e.snd)

theorem continuous_contactArcParam (P : LinePacking 3 N) (e : ContactDart P) :
    Continuous (contactArcParam P e) := by
  exact ((continuous_sphericalArc (norm_liftedPoint P.property.1 e.fst)
    (norm_liftedPoint P.property.1 e.snd)
    (by rw [e.adj.2]; linarith only [coherence_nonneg P.val])).comp
    continuous_subtype_val).subtype_mk _

theorem contactArcParam_injective (P : LinePacking 3 N) (e : ContactDart P) :
    Function.Injective (contactArcParam P e) := by
  intro s t h
  apply Subtype.ext
  exact sphericalArc_injective (norm_liftedPoint P.property.1 e.fst)
    (norm_liftedPoint P.property.1 e.snd)
    (by rw [e.adj.2]; linarith only [coherence_nonneg P.val])
    (by rw [e.adj.2]; exact P.property.coherence_lt_one) (congrArg Subtype.val h)

theorem isClosedEmbedding_contactArcParam (P : LinePacking 3 N) (e : ContactDart P) :
    Topology.IsClosedEmbedding (contactArcParam P e) :=
  (continuous_contactArcParam P e).isClosedEmbedding (contactArcParam_injective P e)

theorem range_contactArcParam (P : LinePacking 3 N) (e : ContactDart P) :
    Set.range (contactArcParam P e) = sphereContactArc P e := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact sphericalArc_mem_sphericalSegment (norm_liftedPoint P.property.1 e.fst)
      (norm_liftedPoint P.property.1 e.snd)
      (by rw [e.adj.2]; linarith only [coherence_nonneg P.val]) t.property
  · intro hz
    change z.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) at hz
    rw [sphericalSegment_eq_image_arc
      (norm_liftedPoint P.property.1 e.fst) (norm_liftedPoint P.property.1 e.snd)
      (by rw [e.adj.2]; linarith only [coherence_nonneg P.val])] at hz
    obtain ⟨t,ht,heq⟩ := hz
    exact ⟨⟨t,ht⟩,Subtype.ext heq⟩

theorem contactArcParam_mem (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) : contactArcParam P e t ∈ sphereContactArc P e :=
  range_contactArcParam P e ▸ Set.mem_range_self t

theorem contactArcParam_symm (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    contactArcParam P e.symm (unitInterval.symm t) = contactArcParam P e t := by
  apply Subtype.ext
  change sphericalArc (liftedPoint P.val e.snd) (liftedPoint P.val e.fst)
    (1-(t : ℝ)) = sphericalArc (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) t
  simp only [sphericalArc,sub_sub_cancel,add_comm]

theorem contactArcParam_antipode (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    contactArcParam P (contactDartAntipode P e) t =
      unitSphereAntipode (contactArcParam P e t) := by
  apply Subtype.ext
  change sphericalArc (liftedPoint P.val (liftedAntipode e.fst))
    (liftedPoint P.val (liftedAntipode e.snd)) t = -sphericalArc _ _ t
  rw [liftedPoint_antipode,liftedPoint_antipode]
  simp only [sphericalArc,smul_neg,← neg_add,NormedSpace.normalize_neg]

theorem contactArcParam_antipode_symm (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    contactArcParam P (contactDartAntipode P e.symm) (unitInterval.symm t) =
      unitSphereAntipode (contactArcParam P e t) := by
  rw [contactArcParam_antipode,contactArcParam_symm]

end LinePackings
