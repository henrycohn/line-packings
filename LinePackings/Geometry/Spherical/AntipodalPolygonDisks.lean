module

public import LinePackings.Geometry.Spherical.SphericalBoundedDiskCharts
public import LinePackings.Geometry.Spherical.SphericalRegionTransport
public import LinePackings.Geometry.FixedPointFreeRegionExchange
public import LinePackings.Geometry.OppositeClockedDiskCharts

/-! # The two actual exchanged disks of the original antipodal marked curve

Only the original marked straight curve, supplied whole-sphere map and
already proved boundary half-turn are inputs. Both actual components, all
prior data, both complete disk charts and exactly-one nonboundary placement
are constructed internally, using the proved ordinary disk fixed-point theorem.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_antipodal_sphericalPolygon_clocked_disks {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (F : AddCircle (n : ℝ) → UnitSphere W) (T : UnitSphere W ≃ₜ OnePoint ℂ)
    (hTF : ∀ x, T (F x) = (c x : OnePoint ℂ)) (a : AddCircle (n : ℝ))
    (hhalf : ∀ x, F (x+a) = unitSphereAntipode (F x)) :
    ∃ α : ℂ, α ≠ 0 ∧ Function.Injective (fun i : Fin n => (α*cyclicPolygon c i).im) ∧
    ∃ U V : Set ℂ,
      U = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 1} ∧
      V = {z | z ∉ Set.range c ∧ polygonRayParity (fun i => α*cyclicPolygon c i) (α*z) = 0} ∧
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧
      U ∪ V = (Set.range c)ᶜ ∧ frontier U = Set.range c ∧ frontier V = Set.range c ∧
      IsCompact (closure U) ∧ closure U = Vᶜ ∧ closure V = Uᶜ ∧
      closure U ∩ closure V = Set.range c ∧ closure U ∪ closure V = Set.univ ∧
      interior (closure U) = U ∧ interior (closure V) = V ∧
      IsLocallyConstant (fun z : {z : ℂ // z ∉ Set.range c} =>
        polygonRayParity (fun i => α*cyclicPolygon c i) (α*z.val)) ∧
      IsConnected U ∧ IsConnected V ∧ IsPathConnected U ∧ IsPathConnected V ∧ U ≠ V ∧
      ¬ Bornology.IsBounded V ∧
      (∀ z ∈ Set.range c, ∀ N : Set ℂ, IsOpen N → z ∈ N →
        ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
          IsPathConnected (U ∩ W) ∧ IsPathConnected (V ∩ W)) ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x ∈ V, connectedComponentIn (Set.range c)ᶜ x = V) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      Set.range (fun x : {z : ℂ // z ∉ Set.range c} => connectedComponentIn (Set.range c)ᶜ x.val) =
        {U,V} ∧
    ∃ B : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      B '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      B '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      (∀ x, (B (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x) ∧
    ∃ S₁ S₂ : Set (UnitSphere W),
      S₁ = T ⁻¹' ((↑) '' U) ∧ S₂ = (T ⁻¹' ((↑) '' closure U))ᶜ ∧
      T '' S₁ = (↑) '' U ∧ T '' S₂ = ((↑) '' closure U)ᶜ ∧
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' (T '' S₂) = V ∧
      IsOpen S₁ ∧ IsOpen S₂ ∧ S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧
      S₁ ∪ S₂ = (Set.range F)ᶜ ∧ frontier S₁ = Set.range F ∧ frontier S₂ = Set.range F ∧
      IsCompact (closure S₁) ∧ IsCompact (closure S₂) ∧
      closure S₁ ∩ closure S₂ = Set.range F ∧ closure S₁ ∪ closure S₂ = Set.univ ∧
      interior (closure S₁) = S₁ ∧ interior (closure S₂) = S₂ ∧
      T.symm ∞ ∈ S₂ ∧ T.symm ∞ ∉ closure S₁ ∧
      IsConnected S₁ ∧ IsConnected S₂ ∧ S₁ ≠ S₂ ∧
      (∀ x ∈ S₁, connectedComponentIn (Set.range F)ᶜ x = S₁) ∧
      (∀ x ∈ S₂, connectedComponentIn (Set.range F)ᶜ x = S₂) ∧
      Set.range (fun x : {z : UnitSphere W // z ∉ Set.range F} => connectedComponentIn (Set.range F)ᶜ x.val) =
        {S₁,S₂} ∧
      unitSphereAntipode '' S₁ = S₂ ∧ unitSphereAntipode '' S₂ = S₁ ∧
      unitSphereAntipode '' closure S₁ = closure S₂ ∧ unitSphereAntipode '' closure S₂ = closure S₁ ∧
    ∃ H₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S₁,
      (∀ z, (H₁ z).val = T.symm ((B z).val : OnePoint ℂ)) ∧
      H₁ '' {z | ‖z.val‖ < 1} = {z : closure S₁ | z.val ∈ S₁} ∧
      H₁ '' {z | ‖z.val‖ = 1} = {z : closure S₁ | z.val ∈ Set.range F} ∧
      (∀ x, (H₁ (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = F x) ∧
    ∃ K : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∀ x, K (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x) =
        standardDiskBoundaryPoint (n : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) (x-a)) ∧
      (∀ z, ‖(K z).val‖ = ‖z.val‖) ∧
      K '' {z | ‖z.val‖ < 1} = {z | ‖z.val‖ < 1} ∧
      K '' {z | ‖z.val‖ = 1} = {z | ‖z.val‖ = 1} ∧
    ∃ H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S₂,
      (∀ z, (H₂ z).val = unitSphereAntipode (H₁ (K z)).val) ∧
      H₂ '' {z | ‖z.val‖ < 1} = {z : closure S₂ | z.val ∈ S₂} ∧
      H₂ '' {z | ‖z.val‖ = 1} = {z : closure S₂ | z.val ∈ Set.range F} ∧
      (∀ x, (H₂ (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = F x) ∧
      ∀ x : UnitSphere W, x ∉ Set.range F →
        (x ∈ S₁ ∧ unitSphereAntipode x ∉ S₁) ∨ (x ∉ S₁ ∧ unitSphereAntipode x ∈ S₁) := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange,
    B,hBopen,hBsphere,hBclock⟩ := exists_cyclicPolygon_clocked_bounded_disk hn c hc hseg
  obtain ⟨S₁,S₂,hS₁def,hS₂def,hT₁,hT₂,hfinite,hS₁open,hS₂open,hS₁ne,hS₂ne,hSdis,hScover,
    hfS₁,hfS₂,hScompact₁,hScompact₂,hSinter,hSunion,hSint₁,hSint₂,hpoleIn,hpoleOut,
    hSC₁,hSC₂,hSneq,hScomponent₁,hScomponent₂,hScomponentRange⟩ :=
    exists_connected_spherical_regions_of_planar_regions c F T hTF U V ho hfU hcompact hcompU hintU hCU hCV hVunbounded
  subst S₁
  subst S₂
  let S₁ : Set (UnitSphere W) := T ⁻¹' ((↑) '' U)
  let S₂ : Set (UnitSphere W) := (T ⁻¹' ((↑) '' closure U))ᶜ
  obtain ⟨H₁,hH₁value,hH₁open,hH₁sphere,hH₁clock,_⟩ := exists_lifted_clocked_region_disk_chart
    (n : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) c F T hTF U ho hfU hcompact B hBclock
  have hΓ := antipode_image_curve_of_halfturn (n : ℝ) F a hhalf
  obtain ⟨hA₁,hA₂,hAcl₁,hAcl₂⟩ := fixedPointFree_homeomorph_exchanges_components
    unitSphereAntipode (fun x => unitSphereAntipode_ne x) (Set.range F) S₁ S₂ hΓ
    hS₁ne hSdis hScover hScomponent₁ hScomponent₂ H₁
  obtain ⟨K,hK,hKnorm,hKopen,hKsphere,H₂,hH₂value,hH₂clock⟩ := exists_opposite_clocked_disk_chart
    (n : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) a unitSphereAntipode
    (closure S₁) (closure S₂) hAcl₁ F hhalf H₁ hH₁clock
  obtain ⟨hH₂open,hH₂sphere⟩ := clocked_disk_chart_images (n : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) F S₂ hS₂open hfS₂ H₂ hH₂clock
  have hmem (x : UnitSphere W) : unitSphereAntipode x ∈ S₁ ↔ x ∈ S₂ := by
    constructor
    · intro hx
      obtain ⟨y,hy,heq⟩ := (Set.ext_iff.mp hA₂ (unitSphereAntipode x)).mpr hx
      exact unitSphereAntipode.injective heq ▸ hy
    · intro hx
      exact hA₂ ▸ Set.mem_image_of_mem unitSphereAntipode hx
  refine ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange,
    B,hBopen,hBsphere,hBclock,S₁,S₂,rfl,rfl,hT₁,hT₂,hfinite,hS₁open,hS₂open,hS₁ne,hS₂ne,
    hSdis,hScover,hfS₁,hfS₂,hScompact₁,hScompact₂,hSinter,hSunion,hSint₁,hSint₂,hpoleIn,hpoleOut,
    hSC₁,hSC₂,hSneq,hScomponent₁,hScomponent₂,hScomponentRange,hA₁,hA₂,hAcl₁,hAcl₂,
    H₁,hH₁value,hH₁open,hH₁sphere,hH₁clock,K,hK,hKnorm,hKopen,hKsphere,
    H₂,hH₂value,hH₂open,hH₂sphere,hH₂clock,?_⟩
  intro x hx
  have hm : x ∈ S₁ ∪ S₂ := hScover.symm ▸ hx
  rcases hm with hx₁ | hx₂
  · exact Or.inl ⟨hx₁,fun h => Set.disjoint_left.mp hSdis hx₁ ((hmem x).mp h)⟩
  · exact Or.inr ⟨fun h => Set.disjoint_left.mp hSdis h hx₂,(hmem x).mpr hx₂⟩

end LinePackings
