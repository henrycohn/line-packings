module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Complete finite curves in one supplied compactification

The original pointwise diagram identifies the entire curve pullback. It
also derives the planar embedding of an original spherical arc, rather
than requiring an extra straightening or embedding certificate.
-/

public section

namespace LinePackings

theorem preimage_finite_curve_range {X I : Type*} [TopologicalSpace X]
    (T : X ≃ₜ OnePoint ℂ) (c : I → ℂ) (F : I → X)
    (hTF : ∀ t, T (F t) = (c t : OnePoint ℂ)) :
    T ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Set.range c) = Set.range F := by
  ext z
  constructor
  · rintro ⟨w,⟨t,rfl⟩,heq⟩
    exact ⟨t,T.injective ((hTF t).trans heq)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨c t,Set.mem_range_self t,(hTF t).symm⟩

theorem isClosedEmbedding_planar_arc_of_onePoint_diagram {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ OnePoint ℂ) (A : unitInterval → ℂ) (a : unitInterval → X)
    (ha : Topology.IsClosedEmbedding a) (hTA : ∀ t, T (a t) = (A t : OnePoint ℂ)) :
    Topology.IsClosedEmbedding A := by
  have hcont : Continuous (fun t : unitInterval => (A t : OnePoint ℂ)) := by
    have h := T.continuous.comp ha.continuous
    exact (funext hTA) ▸ h
  have hAcont : Continuous A := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr hcont
  apply hAcont.isClosedEmbedding
  intro s t hst
  apply ha.injective
  exact T.injective ((hTA s).trans ((congrArg ((↑) : ℂ → OnePoint ℂ) hst).trans (hTA t).symm))

theorem isConnected_pullback_finite_image {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ OnePoint ℂ) {U : Set ℂ} (hU : IsConnected U) :
    IsConnected (T ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' U)) := by
  rw [← T.image_symm]
  exact (hU.image ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe.continuousOn).image
    T.symm T.symm.continuous.continuousOn

end LinePackings
