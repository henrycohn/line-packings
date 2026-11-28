module

public import LinePackings.Geometry.Contact.ContactComponents
public import LinePackings.Geometry.Topology.ArcTangents
public import LinePackings.Geometry.Contact.LiftedContactStars
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximizing pairs in distinct contact components

Compactness supplies an actual maximizing pair. Its scalar product is strictly
between minus one and one: disjointness gives the upper bound, while a
nondegenerate edge gives the lower bound. Strict contact stars exclude every
vertex from such a maximum using a genuine outgoing arc variation.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem exists_maximizing_component_pair {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) {u v : LiftedVertex N}
    (hu : ∃ w, (liftedContactGraph X).Adj u w)
    (hv : ∃ w, (liftedContactGraph X).Adj v w)
    (hnot : ¬ (liftedContactGraph X).Reachable u v) :
    ∃ x ∈ liftedComponentTrace X u, ∃ y ∈ liftedComponentTrace X v,
      -1 < inner ℝ x y ∧ inner ℝ x y < 1 ∧
      ∀ a ∈ liftedComponentTrace X u, ∀ b ∈ liftedComponentTrace X v,
        inner ℝ a b ≤ inner ℝ x y := by
  obtain ⟨a, ha, b, hb, hab⟩ := liftedComponentTrace_nontrivial hunit hc hu
  have hcompact := (isCompact_liftedComponentTrace hunit u).prod
    (isCompact_liftedComponentTrace hunit v)
  have hne : (liftedComponentTrace X u ×ˢ liftedComponentTrace X v).Nonempty :=
    ⟨(a, liftedPoint X v), ha, liftedPoint_mem_liftedComponentTrace hunit hv⟩
  have hcont : Continuous (fun z : Space d × Space d => inner ℝ z.1 z.2) :=
    continuous_fst.inner continuous_snd
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  have hxnorm := norm_eq_one_of_mem_liftedComponentTrace hx
  have hynorm := norm_eq_one_of_mem_liftedComponentTrace hy
  have hglobal (r) (hr : r ∈ liftedComponentTrace X u)
      (s) (hs : s ∈ liftedComponentTrace X v) : inner ℝ r s ≤ inner ℝ x y :=
    @hmax (r, s) ⟨hr, hs⟩
  have hxyne : x ≠ y := by
    intro h
    exact Set.disjoint_left.mp (disjoint_liftedComponentTrace_of_not_reachable hunit hc hnot)
      (h ▸ hx) hy
  have hhi : inner ℝ x y < 1 :=
    lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one hxnorm hynorm)
      (fun h => hxyne ((inner_eq_one_iff_of_norm_eq_one hxnorm hynorm).mp h))
  have hsome : ∃ z ∈ liftedComponentTrace X u, z ≠ -y := by
    by_cases hay : a = -y
    · exact ⟨b, hb, fun hby => hab (hay.trans hby.symm)⟩
    · exact ⟨a, ha, hay⟩
  obtain ⟨z, hz, hzy⟩ := hsome
  have hznorm := norm_eq_one_of_mem_liftedComponentTrace hz
  have hbound := abs_real_inner_le_norm z y
  rw [hznorm, hynorm, one_mul] at hbound
  have hzlo : -1 < inner ℝ z y :=
    lt_of_le_of_ne (abs_le.mp hbound).1
      (fun h => hzy ((inner_eq_neg_one_iff_of_norm_eq_one hznorm hynorm).mp h.symm))
  exact ⟨x, hx, y, hy, hzlo.trans_le (hglobal z hz y hy), hhi, hglobal⟩

theorem not_isMaxOn_inner_lifted_vertex {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) {u a : LiftedVertex N} {y : Space d}
    (ha : liftedPoint X a ∈ liftedComponentTrace X u) (hy : ‖y‖ = 1)
    (hlo : -1 < inner ℝ (liftedPoint X a) y) (hhi : inner ℝ (liftedPoint X a) y < 1) :
    ¬ IsMaxOn (fun x => inner ℝ x y) (liftedComponentTrace X u) (liftedPoint X a) := by
  intro hmax
  let p := liftedPoint X a
  let z := y-inner ℝ p y • p
  have hp : ‖p‖ = 1 := norm_liftedPoint hunit a
  have hz : z ≠ 0 := tangentProjection_ne_zero hp hy hlo hhi
  have htunit : ‖NormedSpace.normalize z‖ = 1 := NormedSpace.norm_normalize hz
  have htperp : inner ℝ p (NormedSpace.normalize z) = 0 := by
    simp only [NormedSpace.normalize, real_inner_smul_right, z,
      inner_tangentProjection hp, mul_zero]
  obtain ⟨hreach, hne⟩ := reachable_of_liftedPoint_mem_trace hunit hc1 ha
  obtain ⟨b, hab, hpos⟩ := liftedContactGraph_strict_star hunit hc0 hstar a hne
    (NormedSpace.normalize z) htunit htperp
  let q := liftedPoint X b
  have hq : ‖q‖ = 1 := norm_liftedPoint hunit b
  have hpq : inner ℝ p q = coherence X := hab.2
  change 0 < inner ℝ (NormedSpace.normalize z) q at hpos
  rw [NormedSpace.normalize, real_inner_smul_left] at hpos
  have hraw : 0 < inner ℝ z q :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hz))).mp hpos
  have hout : 0 < inner ℝ (q-inner ℝ p q • p) y := by
    change 0 < inner ℝ (y-inner ℝ p y • p) q at hraw
    simp only [inner_sub_left, real_inner_smul_left] at hraw ⊢
    rw [real_inner_comm y q]
    nlinarith only [hraw]
  have hpqlo : -1 < inner ℝ p q := by rw [hpq]; linarith only [hc0]
  have hpqhi : inner ℝ p q < 1 := by rwa [hpq]
  have hdir : 0 < inner ℝ (NormedSpace.normalize (q-inner ℝ p q • p)) y := by
    rw [NormedSpace.normalize, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr
      (tangentProjection_ne_zero hp hq hpqlo hpqhi))) hout
  have hincrease := eventually_inner_tangentMotion_gt (x := p) hdir
  have harc := eventually_tangentProjection_mem_arc hp hq hpqlo hpqhi
  obtain ⟨t, ht, htarc⟩ := (hincrease.and harc).exists
  exact (not_le_of_gt ht) (hmax (contact_arc_subset_liftedComponentTrace hreach hab htarc))

/-- Stationarity is obtained along an actual two-sided edge motion, after
the strict-star argument has excluded all vertices of the trace. -/
theorem exists_stationary_component_tangent {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) {u : LiftedVertex N} {x y : Space d}
    (hx : x ∈ liftedComponentTrace X u) (hy : ‖y‖ = 1)
    (hlo : -1 < inner ℝ x y) (hhi : inner ℝ x y < 1)
    (hmax : IsMaxOn (fun z => inner ℝ z y) (liftedComponentTrace X u) x) :
    ∃ w : Space d, ‖w‖ = 1 ∧ inner ℝ x w = 0 ∧ inner ℝ y w = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x w t ∈ liftedComponentTrace X u := by
  have hnot (a : LiftedVertex N) : x ≠ liftedPoint X a := by
    rintro rfl
    exact not_isMaxOn_inner_lifted_vertex hunit hc0 hc1 hstar hx hy hlo hhi hmax
  obtain ⟨a, b, hreach, hab, hxarc⟩ := mem_liftedComponentTrace.mp hx
  have hlo' : -1 < inner ℝ (liftedPoint X a) (liftedPoint X b) := by
    rw [hab.2]
    linarith only [hc0]
  have hhi' : inner ℝ (liftedPoint X a) (liftedPoint X b) < 1 := by rwa [hab.2]
  obtain ⟨w, hw, hxw, hmotion⟩ := exists_unit_tangent_in_arc
    (norm_liftedPoint hunit a) (norm_liftedPoint hunit b) hlo' hhi' hxarc (hnot a) (hnot b)
  have htrace : ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x w t ∈ liftedComponentTrace X u :=
    hmotion.mono fun _ ht => contact_arc_subset_liftedComponentTrace hreach hab ht
  have hlocal : IsLocalMax (fun t => inner ℝ (tangentMotion x w t) y) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (tangentMotion x w t) y ≤
      inner ℝ (tangentMotion x w 0) y
    rw [tangentMotion_zero]
    exact htrace.mono fun _ ht => hmax ht
  refine ⟨w, hw, hxw, ?_, htrace⟩
  rw [real_inner_comm]
  exact inner_eq_zero_of_localMax_tangentMotion hlocal

end LinePackings
