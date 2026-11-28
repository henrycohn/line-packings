module

public import LinePackings.Geometry.Contact.ContactTrace
public import LinePackings.Geometry.Contact.ContactConnectedness
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # The convex hull of the actual nonisolated contact vertices

Strict stars and positive coherence force this antipodal finite core to span
the ambient three-dimensional space. Its convex hull consequently contains
the origin in its interior. Isolated packing points are not hull generators.
-/

@[expose] public section

namespace LinePackings

open scoped Pointwise

variable {N : ℕ}

noncomputable def contactCorePoints (P : LinePacking 3 N) : Set (Space 3) :=
  liftedPoint P.val '' (liftedContactGraph P.val).support

noncomputable def contactCoreHull (P : LinePacking 3 N) : Set (Space 3) :=
  convexHull ℝ (contactCorePoints P)

theorem contactCorePoints_finite (P : LinePacking 3 N) : (contactCorePoints P).Finite :=
  (Set.toFinite _).image _

theorem norm_eq_one_of_mem_contactCorePoints (P : LinePacking 3 N) {x : Space 3}
    (hx : x ∈ contactCorePoints P) : ‖x‖ = 1 := by
  obtain ⟨u,_,rfl⟩ := hx
  exact norm_liftedPoint P.property.1 u

theorem contactCorePoints_neg (P : LinePacking 3 N) : -contactCorePoints P = contactCorePoints P := by
  have hmap {x : Space 3} (hx : x ∈ contactCorePoints P) : -x ∈ contactCorePoints P := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv⟩ := (SimpleGraph.mem_support _).mp hu
    refine ⟨liftedAntipode u,?_,liftedPoint_antipode _ _⟩
    exact ((liftedContactGraph_antipodal_iff P.val u v).mpr hv).mem_support_left
  ext x
  change -x ∈ contactCorePoints P ↔ x ∈ contactCorePoints P
  exact ⟨fun h => by simpa only [neg_neg] using hmap h,fun h => hmap h⟩

theorem convex_contactCoreHull (P : LinePacking 3 N) : Convex ℝ (contactCoreHull P) :=
  convex_convexHull _ _

theorem isCompact_contactCoreHull (P : LinePacking 3 N) : IsCompact (contactCoreHull P) :=
  (contactCorePoints_finite P).isCompact_convexHull ℝ

theorem contactCoreHull_neg (P : LinePacking 3 N) : -contactCoreHull P = contactCoreHull P := by
  rw [contactCoreHull,← convexHull_neg,contactCorePoints_neg]

theorem contactDart_fst_mem_core (P : LinePacking 3 N) (e : ContactDart P) :
    liftedPoint P.val e.fst ∈ contactCorePoints P :=
  ⟨e.fst,e.adj.mem_support_left,rfl⟩

theorem contactDart_snd_mem_core (P : LinePacking 3 N) (e : ContactDart P) :
    liftedPoint P.val e.snd ∈ contactCorePoints P :=
  ⟨e.snd,e.adj.mem_support_right,rfl⟩

theorem zero_mem_contactCoreHull (P : LinePacking 3 N) (hc : 0 < coherence P.val) :
    (0 : Space 3) ∈ contactCoreHull P := by
  obtain ⟨u,v,huv⟩ := exists_lifted_contact_edge hc
  have hu : liftedPoint P.val u ∈ contactCoreHull P :=
    subset_convexHull ℝ _ (contactDart_fst_mem_core P ⟨(u,v),huv⟩)
  have hneg : -liftedPoint P.val u ∈ contactCoreHull P := by
    rw [← contactCoreHull_neg P]
    simpa only [Set.mem_neg,neg_neg] using hu
  have h := convex_contactCoreHull P hu hneg (a := (1:ℝ)/2) (b := (1:ℝ)/2)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_neg,add_neg_cancel] using h

theorem span_contactCorePoints (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : Submodule.span ℝ (contactCorePoints P) = ⊤ := by
  let W := Submodule.span ℝ (contactCorePoints P)
  apply (Submodule.orthogonal_eq_bot_iff).mp
  apply le_antisymm _ bot_le
  intro w hw
  change w = 0
  by_contra hw0
  let t := NormedSpace.normalize w
  have ht : ‖t‖ = 1 := NormedSpace.norm_normalize hw0
  have horth (u : LiftedVertex N) (hu : u ∈ (liftedContactGraph P.val).support) :
      inner ℝ (liftedPoint P.val u) t = 0 := by
    have huW : liftedPoint P.val u ∈ W := Submodule.subset_span ⟨u,hu,rfl⟩
    change inner ℝ (liftedPoint P.val u) (‖w‖⁻¹ • w) = 0
    rw [real_inner_smul_right,W.inner_right_of_mem_orthogonal huW hw,mul_zero]
  obtain ⟨u,v,huv⟩ := exists_lifted_contact_edge hc
  obtain ⟨z,hz,hpos⟩ := liftedContactGraph_strict_star P.property.1 hc hstar u ⟨v,huv⟩
    t ht (horth u huv.mem_support_left)
  rw [real_inner_comm,horth z hz.mem_support_right] at hpos
  exact (lt_irrefl 0) hpos

theorem affineSpan_contactCoreHull (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : affineSpan ℝ (contactCoreHull P) = ⊤ := by
  have hspan : Submodule.span ℝ (contactCoreHull P) = ⊤ := by
    apply top_unique
    rw [← span_contactCorePoints P hc hstar]
    exact Submodule.span_mono (subset_convexHull ℝ _)
  rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (zero_mem_contactCoreHull P hc)),hspan]
  rfl

theorem zero_mem_interior_contactCoreHull (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : (0 : Space 3) ∈ interior (contactCoreHull P) := by
  obtain ⟨x,hx⟩ := (convex_contactCoreHull P).interior_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_contactCoreHull P hc hstar)
  have hneg : -x ∈ contactCoreHull P := by
    rw [← contactCoreHull_neg P]
    simpa only [Set.mem_neg,neg_neg] using (interior_subset hx)
  have h := (convex_contactCoreHull P).combo_interior_self_mem_interior hx hneg
    (a := (1:ℝ)/2) (b := (1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_neg,add_neg_cancel] using h

end LinePackings
