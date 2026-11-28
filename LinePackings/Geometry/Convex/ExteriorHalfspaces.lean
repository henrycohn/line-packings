module

public import LinePackings.Geometry.ConnectedPolygonRegions
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Genuine exterior half-planes of the original marked polygon

A nonzero linear functional has an unbounded strict lower half-plane.
Any preconnected unbounded set in the curve complement lies in its actual
unbounded component. The complete edge images supply supporting inequalities
for the whole curve, not only for its marked vertices.
-/

public section

namespace LinePackings

theorem not_isBounded_linearMap_preimage_Iio (f : ℂ →ₗ[ℝ] ℝ) (w : ℂ)
    (hw : 0 < f w) (a : ℝ) : ¬ Bornology.IsBounded {z : ℂ | f z < a} := by
  intro hb
  let F : ℂ →L[ℝ] ℝ := ⟨f,f.continuous_of_finiteDimensional⟩
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp (F.lipschitzWith.isBounded_image hb)
  let q := min (a-1) (-R-1)
  let z := (q/f w) • w
  have hz : f z = q := by
    rw [map_smul]
    change (q/f w)*f w = q
    exact div_mul_cancel₀ q hw.ne'
  have hqa : q < a := (min_le_left _ _).trans_lt (sub_one_lt a)
  have hnorm : |q| ≤ R := by
    have hzS : z ∈ {z : ℂ | f z < a} := by change f z < a; rw [hz]; exact hqa
    have hm : F z ∈ F '' {z : ℂ | f z < a} := Set.mem_image_of_mem F hzS
    have hn := hR _ hm
    change ‖f z‖ ≤ R at hn
    rwa [Real.norm_eq_abs,hz] at hn
  have hq := min_le_right (a-1) (-R-1)
  have hneg := neg_le_abs q
  change q ≤ -R-1 at hq
  linarith only [hnorm,hq,hneg]

theorem preconnected_unbounded_subset_exterior {B U V S : Set ℂ}
    (hcover : U ∪ V = Bᶜ) (hbounded : Bornology.IsBounded U)
    (hcomponent : ∀ x ∈ U, connectedComponentIn Bᶜ x = U)
    (hS : IsPreconnected S) (havoid : S ⊆ Bᶜ) (hunbounded : ¬ Bornology.IsBounded S) : S ⊆ V := by
  intro x hx
  have hUV : x ∈ U ∪ V := by rw [hcover]; exact havoid hx
  rcases hUV with hxU | hxV
  · have hsub := hS.subset_connectedComponentIn hx havoid
    rw [hcomponent x hxU] at hsub
    exact False.elim (hunbounded (hbounded.subset hsub))
  · exact hxV

theorem cyclicPolygon_linearMap_lower_bound {n : ℕ} (hn : 0 < n)
    (c : AddCircle (n : ℝ) → ℂ)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (f : ℂ →ₗ[ℝ] ℝ) (a : ℝ) (hvertex : ∀ i, a ≤ f (cyclicPolygon c i)) :
    ∀ z ∈ Set.range c, a ≤ f z := by
  intro z hz
  rw [← cyclicPolygon_boundary hn c hseg] at hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  rw [cyclicPolygon_edgeSet] at hi
  exact ((convex_Ici a).linear_preimage f).segment_subset (hvertex i) (hvertex _) hi

end LinePackings
