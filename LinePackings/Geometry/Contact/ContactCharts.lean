module

public import LinePackings.Geometry.Contact.ContactTangents
public import LinePackings.Geometry.Contact.ContactLocalTrace
public import LinePackings.Geometry.Spherical.GnomonicSegments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Gnomonic charts of actual positive contact arcs

Every positive contact arc lies entirely in the hemisphere of either
endpoint. Its affine image is a complete straight segment; after subtracting
the pole, its outgoing direction is the actual normalized contact tangent.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

noncomputable def contactVertexPole (P : LinePacking 3 N) (u : LiftedVertex N) :
    OpenHemisphere (liftedSpherePoint P u) :=
  ⟨liftedSpherePoint P u,self_mem_hemisphere _⟩

noncomputable def contactVertexNeighbor (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) : OpenHemisphere (liftedSpherePoint P e.fst) :=
  ⟨liftedSpherePoint P e.snd,by
    change 0 < inner ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)
    rw [e.adj.2]
    exact hc⟩

noncomputable def contactVertexArc (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) : Set (OpenHemisphere (liftedSpherePoint P e.fst)) :=
  hemisphereSphericalSegment _ (contactVertexPole P e.fst) (contactVertexNeighbor P e hc)

theorem contactVertexArc_image (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) :
    (fun z : OpenHemisphere (liftedSpherePoint P e.fst) => z.val.val) '' contactVertexArc P e hc =
      sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) :=
  image_hemisphereSphericalSegment _ (contactVertexPole P e.fst) (contactVertexNeighbor P e hc)

theorem gnomonicProjection_contactVertexPole (P : LinePacking 3 N) (u : LiftedVertex N) :
    (gnomonicProjection (liftedSpherePoint P u) (contactVertexPole P u)).val = liftedPoint P.val u := by
  rw [gnomonicProjection_val]
  change (inner ℝ (liftedPoint P.val u) (liftedPoint P.val u))⁻¹ • liftedPoint P.val u = _
  rw [real_inner_self_eq_norm_sq,norm_liftedPoint P.property.1,one_pow,inv_one,one_smul]

theorem gnomonicProjection_contactVertexNeighbor (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) :
    (gnomonicProjection (liftedSpherePoint P e.fst) (contactVertexNeighbor P e hc)).val =
      (coherence P.val)⁻¹ • liftedPoint P.val e.snd := by
  rw [gnomonicProjection_val]
  change (inner ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd))⁻¹ • liftedPoint P.val e.snd = _
  rw [e.adj.2]

theorem gnomonic_contactArc_image (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) :
    gnomonicProjection (liftedSpherePoint P e.fst) '' contactVertexArc P e hc =
      {z : GnomonicPlane (liftedSpherePoint P e.fst) |
        z.val ∈ segment ℝ (liftedPoint P.val e.fst) ((coherence P.val)⁻¹ • liftedPoint P.val e.snd)} := by
  rw [contactVertexArc,gnomonicProjection_image_segment,
    gnomonicProjection_contactVertexPole,gnomonicProjection_contactVertexNeighbor]

theorem gnomonic_contact_direction (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) :
    (gnomonicProjection (liftedSpherePoint P e.fst) (contactVertexNeighbor P e hc)).val-
      liftedPoint P.val e.fst =
        (Real.sqrt (1-(coherence P.val)^2)/coherence P.val) • contactTangent P e := by
  rw [gnomonicProjection_contactVertexNeighbor,liftedPoint_eq_of_contactTangent P e,
    smul_add,smul_smul,inv_mul_cancel₀ (ne_of_gt hc),one_smul]
  rw [smul_smul,div_eq_mul_inv]
  module

theorem gnomonic_contact_radius_pos (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) : 0 < Real.sqrt (1-(coherence P.val)^2)/coherence P.val := by
  rw [← norm_contactTangentVector P e]
  exact div_pos (norm_pos_iff.mpr (contactTangentVector_ne_zero P e)) hc

end LinePackings
