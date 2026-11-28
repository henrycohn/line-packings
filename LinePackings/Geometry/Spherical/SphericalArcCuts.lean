module

public import LinePackings.Geometry.SuppliedArcCuts
public import LinePackings.Geometry.Spherical.SphericalBoundedDiskCharts
public import LinePackings.Geometry.FiniteCurveTransport
import LinePackings.Geometry.SuppliedContactPlanarEdges

/-! # Both actual arc-cut disks in the same supplied spherical coordinates

The original spherical curve, arc, region and T are retained at every point.
The planar arc embedding is derived from the original spherical embedding.
All child regions, whole disk charts, old boundary clocks and opposite arc
parameters are constructed, including the exact two remaining components.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_spherical_clocked_arc_cut {V : Type*} [NormedAddCommGroup V]
    {n l : ℕ} (hn : 3 ≤ n) (hl : 0 < l)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (Φ : AddCircle (n : ℝ) → UnitSphere V) (T : UnitSphere V ≃ₜ OnePoint ℂ)
    (hTΦ : ∀ x, T (Φ x) = (c x : OnePoint ℂ))
    (U : Set ℂ) (hUoff : U ⊆ (Set.range c)ᶜ) (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (S : Set (UnitSphere V)) (hS : S = T ⁻¹' ((↑) '' U))
    (j k : Fin n) (A : unitInterval → ℂ) (a : unitInterval → UnitSphere V)
    (ha : Topology.IsClosedEmbedding a) (hTA : ∀ t, T (a t) = (A t : OnePoint ℂ))
    (ha0 : a 0 = Φ (cyclicIntervalPoint j 0)) (ha1 : a 1 = Φ (cyclicIntervalPoint k 0))
    (hAseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1)))
    (hainside : ∀ t, t ≠ 0 → t ≠ 1 → a t ∈ S) :
    IsOpen U ∧ U.Nonempty ∧ IsConnected U ∧
      IsCompact (closure U) ∧ frontier U = Set.range c ∧ interior (closure U) = U ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
      (∀ x, x ∉ Set.range c →
        (Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ x) ↔ x ∈ U)) ∧
      (∀ t, t ≠ 0 → t ≠ 1 → A t ∈ U) ∧ Set.range A ⊆ closure U ∧
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U,
      E '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} ∧
      (∀ x, (E (standardDiskBoundaryPoint (n : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < n))) x)).val = c x) ∧
    ∃ m q : ℕ, m = cyclicIndexDistance j k ∧ m+q = n ∧ 0 < m ∧ 0 < q ∧
      3 ≤ m+l ∧ 3 ≤ q+l ∧
    ∃ F : AddCircle ((m+l : ℕ) : ℝ) → ℂ, ∃ G : AddCircle ((q+l : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding F ∧ Topology.IsClosedEmbedding G ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), G (x : AddCircle ((q+l : ℕ) : ℝ)) =
        c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = A (unitInterval.symm t)) ∧
      (∀ t : unitInterval,
        G (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = A t) ∧
      (∀ i : Fin l, ∀ t, F (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        A (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
      (∀ i : Fin l, ∀ t, G (cyclicIntervalPoint (⟨q+i.val,by omega⟩ : Fin (q+l)) t) =
        A (arcIntervalPoint hl i t)) ∧
      (∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
        segment ℝ (F (cyclicIntervalPoint i 0)) (F (cyclicIntervalPoint (finRotate (m+l) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => G (cyclicIntervalPoint i t)) =
        segment ℝ (G (cyclicIntervalPoint i 0)) (G (cyclicIntervalPoint (finRotate (q+l) i) 0))) ∧
      Set.range F = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc 0 (m : ℝ) ∪ Set.range A ∧
      Set.range G = (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ''
        Set.Icc (m : ℝ) (n : ℝ) ∪ Set.range A ∧
      Set.range F ∩ Set.range G = Set.range A ∧
      Set.range F ∪ Set.range G = Set.range c ∪ Set.range A ∧
      Set.range A ∩ Set.range c = {c (cyclicIntervalPoint j 0),c (cyclicIntervalPoint k 0)} ∧
      (∀ t : unitInterval,
        F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) =
          G (((q : ℝ)+(l : ℝ)*(unitInterval.symm t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ))) ∧
      (∃ x ∈ Set.range F ∩ Set.range c, x ∉ Set.range A) ∧
    ∃ U₁ U₂ : Set ℂ, IsOpen U₁ ∧ IsOpen U₂ ∧ U₁.Nonempty ∧ U₂.Nonempty ∧
      IsConnected U₁ ∧ IsConnected U₂ ∧ IsCompact (closure U₁) ∧ IsCompact (closure U₂) ∧
      frontier U₁ = Set.range F ∧ frontier U₂ = Set.range G ∧
      interior (closure U₁) = U₁ ∧ interior (closure U₂) = U₂ ∧
      (∀ x ∈ U₁, connectedComponentIn (Set.range F)ᶜ x = U₁) ∧
      (∀ x ∈ U₂, connectedComponentIn (Set.range G)ᶜ x = U₂) ∧
      (∀ x, x ∉ Set.range F →
        (Bornology.IsBounded (connectedComponentIn (Set.range F)ᶜ x) ↔ x ∈ U₁)) ∧
      (∀ x, x ∉ Set.range G →
        (Bornology.IsBounded (connectedComponentIn (Set.range G)ᶜ x) ↔ x ∈ U₂)) ∧
      U₁ ⊆ U ∧ U₂ ⊆ U ∧ closure U₁ ⊆ closure U ∧ closure U₂ ⊆ closure U ∧
      Disjoint U₁ U₂ ∧ closure U₁ ∩ closure U₂ = Set.range A ∧
      closure U₁ ∪ closure U₂ = closure U ∧ U₁ ∪ U₂ = U \ Set.range A ∧
      (∀ x ∈ U₁, connectedComponentIn (U \ Set.range A) x = U₁) ∧
      (∀ x ∈ U₂, connectedComponentIn (U \ Set.range A) x = U₂) ∧
    ∃ E₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U₁,
      E₁ '' {z | ‖z.val‖ < 1} = {z : closure U₁ | z.val ∈ U₁} ∧
      E₁ '' {z | ‖z.val‖ = 1} = {z : closure U₁ | z.val ∈ Set.range F} ∧
      (∀ x, (E₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l))) x)).val = F x) ∧
      (∀ t : unitInterval, (E₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l)))
        (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)))).val = A (unitInterval.symm t)) ∧
    ∃ E₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U₂,
      E₂ '' {z | ‖z.val‖ < 1} = {z : closure U₂ | z.val ∈ U₂} ∧
      E₂ '' {z | ‖z.val‖ = 1} = {z : closure U₂ | z.val ∈ Set.range G} ∧
      (∀ x, (E₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l))) x)).val = G x) ∧
      (∀ t : unitInterval, (E₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l)))
        (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)))).val = A t) ∧
    ∃ F₁ : AddCircle ((m+l : ℕ) : ℝ) → UnitSphere V,
    ∃ F₂ : AddCircle ((q+l : ℕ) : ℝ) → UnitSphere V,
      Topology.IsClosedEmbedding F₁ ∧ Topology.IsClosedEmbedding F₂ ∧
      (∀ x, F₁ x = T.symm (F x : OnePoint ℂ)) ∧
      (∀ x, F₂ x = T.symm (G x : OnePoint ℂ)) ∧
      (∀ x, T (F₁ x) = (F x : OnePoint ℂ)) ∧
      (∀ x, T (F₂ x) = (G x : OnePoint ℂ)) ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), F₁ (x : AddCircle ((m+l : ℕ) : ℝ)) =
        Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), F₂ (x : AddCircle ((q+l : ℕ) : ℝ)) =
        Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0)) ∧
      (∀ t : unitInterval,
        F₁ (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = a (unitInterval.symm t)) ∧
      (∀ t : unitInterval,
        F₂ (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = a t) ∧
      (∀ i : Fin l, ∀ t, F₁ (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        a (arcIntervalPoint hl i.rev (unitInterval.symm t))) ∧
      (∀ i : Fin l, ∀ t, F₂ (cyclicIntervalPoint (⟨q+i.val,by omega⟩ : Fin (q+l)) t) =
        a (arcIntervalPoint hl i t)) ∧
      Set.range F₁ ∩ Set.range F₂ = Set.range a ∧
      Set.range F₁ ∪ Set.range F₂ = Set.range Φ ∪ Set.range a ∧
    ∃ D₁ D₂ : Set (UnitSphere V), D₁ = T ⁻¹' ((↑) '' U₁) ∧ D₂ = T ⁻¹' ((↑) '' U₂) ∧
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsConnected D₁ ∧ IsConnected D₂ ∧
      IsCompact (closure D₁) ∧ IsCompact (closure D₂) ∧
      frontier D₁ = Set.range F₁ ∧ frontier D₂ = Set.range F₂ ∧
      interior (closure D₁) = D₁ ∧ interior (closure D₂) = D₂ ∧
      D₁ ⊆ S ∧ D₂ ⊆ S ∧ closure D₁ ⊆ closure S ∧ closure D₂ ⊆ closure S ∧
      Disjoint D₁ D₂ ∧ closure D₁ ∩ closure D₂ = Set.range a ∧
      closure D₁ ∪ closure D₂ = closure S ∧ D₁ ∪ D₂ = S \ Set.range a ∧
      (∀ x ∈ D₁, connectedComponentIn (S \ Set.range a) x = D₁) ∧
      (∀ x ∈ D₂, connectedComponentIn (S \ Set.range a) x = D₂) ∧
    ∃ H₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure D₁,
      (∀ z, (H₁ z).val = T.symm ((E₁ z).val : OnePoint ℂ)) ∧
      H₁ '' {z | ‖z.val‖ < 1} = {z : closure D₁ | z.val ∈ D₁} ∧
      H₁ '' {z | ‖z.val‖ = 1} = {z : closure D₁ | z.val ∈ Set.range F₁} ∧
      (∀ x, (H₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l))) x)).val = F₁ x) ∧
      (∀ t : unitInterval, (H₁ (standardDiskBoundaryPoint ((m+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < m+l)))
        (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)))).val = a (unitInterval.symm t)) ∧
      T.symm ∞ ∉ closure D₁ ∧
    ∃ H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure D₂,
      (∀ z, (H₂ z).val = T.symm ((E₂ z).val : OnePoint ℂ)) ∧
      H₂ '' {z | ‖z.val‖ < 1} = {z : closure D₂ | z.val ∈ D₂} ∧
      H₂ '' {z | ‖z.val‖ = 1} = {z : closure D₂ | z.val ∈ Set.range F₂} ∧
      (∀ x, (H₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l))) x)).val = F₂ x) ∧
      (∀ t : unitInterval, (H₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l)))
        (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)))).val = a t) ∧
      T.symm ∞ ∉ closure D₂ := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  have hA := isClosedEmbedding_planar_arc_of_onePoint_diagram T A a ha hTA
  have hA0 : A 0 = c (cyclicIntervalPoint j 0) := by
    apply OnePoint.coe_injective
    exact (hTA 0).symm.trans ((congrArg T ha0).trans (hTΦ _))
  have hA1 : A 1 = c (cyclicIntervalPoint k 0) := by
    apply OnePoint.coe_injective
    exact (hTA 1).symm.trans ((congrArg T ha1).trans (hTΦ _))
  have hAinside (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : A t ∈ U := by
    have h := hainside t ht0 ht1
    rw [hS] at h
    change T (a t) ∈ (↑) '' U at h
    rw [hTA] at h
    obtain ⟨z,hz,heq⟩ := h
    exact OnePoint.coe_injective heq ▸ hz
  obtain ⟨ho,hU,hCU,hcompact,hfU,hintU,hcomponentU,hcharacterization,hAinU,hAcl,E,hEopen,hEsphere,hEclock,
    m,q,hmdist,hsum,hm,hq,hml,hql,F,G,hF,hG,hFleft,hGleft,hFclose,hGclose,
    hFpiece,hGpiece,hFseg,hGseg,hFrange,hGrange,hCinter,hCunion,hAinter,hreverse,hwitness,
    U₁,U₂,ho₁,ho₂,hu₁,hu₂,hCU₁,hCU₂,hcompact₁,hcompact₂,hf₁,hf₂,hintU₁,hintU₂,
    hcomponentU₁,hcomponentU₂,hchar₁,hchar₂,hU₁U,hU₂U,hcl₁,hcl₂,hchildDis,hclosedInter,hclosedUnion,hopenFill,
    hcutComp₁,hcutComp₂,E₁,hE₁open,hE₁sphere,hE₁clock,hE₁arc,E₂,hE₂open,hE₂sphere,hE₂clock,hE₂arc⟩ :=
    exists_clocked_polygon_arc_cut_in_region hn hl c hc hseg j k A hA hA0 hA1 hAseg U hUoff hUbounded hUcomponent hAinside
  let F₁ (x : AddCircle ((m+l : ℕ) : ℝ)) := T.symm (F x : OnePoint ℂ)
  let F₂ (x : AddCircle ((q+l : ℕ) : ℝ)) := T.symm (G x : OnePoint ℂ)
  let : Fact ((0 : ℝ) < ((m+l : ℕ) : ℝ)) := ⟨Nat.cast_pos.mpr (by omega)⟩
  let : Fact ((0 : ℝ) < ((q+l : ℕ) : ℝ)) := ⟨Nat.cast_pos.mpr (by omega)⟩
  have hTF₁ (x : AddCircle ((m+l : ℕ) : ℝ)) : T (F₁ x) = (F x : OnePoint ℂ) := T.apply_symm_apply _
  have hTF₂ (x : AddCircle ((q+l : ℕ) : ℝ)) : T (F₂ x) = (G x : OnePoint ℂ) := T.apply_symm_apply _
  have hF₁ : Topology.IsClosedEmbedding F₁ := by
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hF.continuous)).isClosedEmbedding
    intro x y hxy
    exact hF.injective (OnePoint.coe_injective (T.symm.injective hxy))
  have hF₂ : Topology.IsClosedEmbedding F₂ := by
    apply (T.symm.continuous.comp (OnePoint.continuous_coe.comp hG.continuous)).isClosedEmbedding
    intro x y hxy
    exact hG.injective (OnePoint.coe_injective (T.symm.injective hxy))
  have hF₁old (x : ℝ) (hx : x ∈ Set.Icc 0 (m : ℝ)) :
      F₁ (x : AddCircle ((m+l : ℕ) : ℝ)) = Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by
    apply T.injective
    rw [hTF₁,hFleft x hx,hTΦ]
  have hF₂old (x : ℝ) (hx : x ∈ Set.Icc 0 (q : ℝ)) :
      F₂ (x : AddCircle ((q+l : ℕ) : ℝ)) = Φ ((x : AddCircle (n : ℝ))+cyclicIntervalPoint k 0) := by
    apply T.injective
    rw [hTF₂,hGleft x hx,hTΦ]
  have hF₁arc (t : unitInterval) :
      F₁ (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = a (unitInterval.symm t) := by
    apply T.injective
    rw [hTF₁,hFclose,hTA]
  have hF₂arc (t : unitInterval) :
      F₂ (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)) = a t := by
    apply T.injective
    rw [hTF₂,hGclose,hTA]
  have hF₁piece (i : Fin l) (t : unitInterval) :
      F₁ (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) =
        a (arcIntervalPoint hl i.rev (unitInterval.symm t)) := by
    apply T.injective
    rw [hTF₁,hFpiece,hTA]
  have hF₂piece (i : Fin l) (t : unitInterval) :
      F₂ (cyclicIntervalPoint (⟨q+i.val,by omega⟩ : Fin (q+l)) t) = a (arcIntervalPoint hl i t) := by
    apply T.injective
    rw [hTF₂,hGpiece,hTA]
  have hpreF := preimage_finite_curve_range T F F₁ hTF₁
  have hpreG := preimage_finite_curve_range T G F₂ hTF₂
  have hpreA := preimage_finite_curve_range T A a hTA
  have hpreΦ := preimage_finite_curve_range T c Φ hTΦ
  have hSinter : Set.range F₁ ∩ Set.range F₂ = Set.range a := by
    rw [← hpreF,← hpreG,← Set.preimage_inter,← Set.image_inter OnePoint.coe_injective,hCinter,hpreA]
  have hSunion : Set.range F₁ ∪ Set.range F₂ = Set.range Φ ∪ Set.range a := by
    rw [← hpreF,← hpreG,← Set.preimage_union,← Set.image_union,hCunion,
      Set.image_union,Set.preimage_union,hpreΦ,hpreA]
  let D₁ : Set (UnitSphere V) := T ⁻¹' ((↑) '' U₁)
  let D₂ : Set (UnitSphere V) := T ⁻¹' ((↑) '' U₂)
  have hD₁open : IsOpen D₁ := (OnePoint.isOpen_image_coe.mpr ho₁).preimage T.continuous
  have hD₂open : IsOpen D₂ := (OnePoint.isOpen_image_coe.mpr ho₂).preimage T.continuous
  have hD₁conn : IsConnected D₁ := isConnected_pullback_finite_image T hCU₁
  have hD₂conn : IsConnected D₂ := isConnected_pullback_finite_image T hCU₂
  have hclD₁ : closure D₁ = T ⁻¹' ((↑) '' closure U₁) := closure_pullback_finite_image_eq T U₁ hcompact₁
  have hclD₂ : closure D₂ = T ⁻¹' ((↑) '' closure U₂) := closure_pullback_finite_image_eq T U₂ hcompact₂
  have hclS : closure S = T ⁻¹' ((↑) '' closure U) := by
    rw [hS,closure_pullback_finite_image_eq T U hcompact]
  have hD₁compact : IsCompact (closure D₁) := by
    rw [hclD₁,← T.image_symm]
    exact (hcompact₁.image OnePoint.continuous_coe).image T.symm.continuous
  have hD₂compact : IsCompact (closure D₂) := by
    rw [hclD₂,← T.image_symm]
    exact (hcompact₂.image OnePoint.continuous_coe).image T.symm.continuous
  have hD₁front : frontier D₁ = Set.range F₁ := by
    rw [hD₁open.frontier_eq,hclD₁]
    change (T ⁻¹' ((↑) '' closure U₁)) \ (T ⁻¹' ((↑) '' U₁)) = _
    rw [← Set.preimage_sdiff,← Set.image_sdiff OnePoint.coe_injective (closure U₁) U₁,
      ← ho₁.frontier_eq,hf₁,hpreF]
  have hD₂front : frontier D₂ = Set.range F₂ := by
    rw [hD₂open.frontier_eq,hclD₂]
    change (T ⁻¹' ((↑) '' closure U₂)) \ (T ⁻¹' ((↑) '' U₂)) = _
    rw [← Set.preimage_sdiff,← Set.image_sdiff OnePoint.coe_injective (closure U₂) U₂,
      ← ho₂.frontier_eq,hf₂,hpreG]
  have hD₁int : interior (closure D₁) = D₁ := by
    rw [hclD₁,← T.preimage_interior,← image_interior_of_isOpenEmbedding OnePoint.isOpenEmbedding_coe,hintU₁]
  have hD₂int : interior (closure D₂) = D₂ := by
    rw [hclD₂,← T.preimage_interior,← image_interior_of_isOpenEmbedding OnePoint.isOpenEmbedding_coe,hintU₂]
  have hD₁in : D₁ ⊆ S := by
    rw [hS]
    exact Set.preimage_mono (Set.image_mono hU₁U)
  have hD₂in : D₂ ⊆ S := by
    rw [hS]
    exact Set.preimage_mono (Set.image_mono hU₂U)
  have hDdis : Disjoint D₁ D₂ := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hxy : x = y := OnePoint.coe_injective (hxz.trans hyz.symm)
    exact Set.disjoint_left.mp hchildDis hx (hxy.symm ▸ hy)
  have hDinter : closure D₁ ∩ closure D₂ = Set.range a := by
    rw [hclD₁,hclD₂,← Set.preimage_inter,← Set.image_inter OnePoint.coe_injective,hclosedInter,hpreA]
  have hDunion : closure D₁ ∪ closure D₂ = closure S := by
    rw [hclD₁,hclD₂,← Set.preimage_union,← Set.image_union,hclosedUnion,← hclS]
  have hDopenFill : D₁ ∪ D₂ = S \ Set.range a := by
    change (T ⁻¹' ((↑) '' U₁)) ∪ (T ⁻¹' ((↑) '' U₂)) = _
    rw [← Set.preimage_union,← Set.image_union,hopenFill,
      Set.image_sdiff OnePoint.coe_injective U (Set.range A),Set.preimage_sdiff,← hS,hpreA]
  have hDcomp₁ (x : UnitSphere V) (hx : x ∈ D₁) : connectedComponentIn (S \ Set.range a) x = D₁ := by
    rw [← hDopenFill]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint hD₁open hD₂open hDdis hD₁conn.isPreconnected hx
  have hDcomp₂ (x : UnitSphere V) (hx : x ∈ D₂) : connectedComponentIn (S \ Set.range a) x = D₂ := by
    rw [← hDopenFill,Set.union_comm]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint hD₂open hD₁open hDdis.symm hD₂conn.isPreconnected hx
  obtain ⟨H₁,hH₁value,hH₁open,hH₁sphere,hH₁clock,hpole₁⟩ := exists_lifted_clocked_region_disk_chart
    ((m+l : ℕ) : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega))) F F₁ T hTF₁
    U₁ ho₁ hf₁ hcompact₁ E₁ hE₁clock
  obtain ⟨H₂,hH₂value,hH₂open,hH₂sphere,hH₂clock,hpole₂⟩ := exists_lifted_clocked_region_disk_chart
    ((q+l : ℕ) : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega))) G F₂ T hTF₂
    U₂ ho₂ hf₂ hcompact₂ E₂ hE₂clock
  refine ⟨ho,hU,hCU,hcompact,hfU,hintU,hcomponentU,hcharacterization,hAinU,hAcl,E,hEopen,hEsphere,hEclock,
    m,q,hmdist,hsum,hm,hq,hml,hql,F,G,hF,hG,hFleft,hGleft,hFclose,hGclose,
    hFpiece,hGpiece,hFseg,hGseg,hFrange,hGrange,hCinter,hCunion,hAinter,hreverse,hwitness,
    U₁,U₂,ho₁,ho₂,hu₁,hu₂,hCU₁,hCU₂,hcompact₁,hcompact₂,hf₁,hf₂,hintU₁,hintU₂,
    hcomponentU₁,hcomponentU₂,hchar₁,hchar₂,hU₁U,hU₂U,hcl₁,hcl₂,hchildDis,hclosedInter,hclosedUnion,hopenFill,
    hcutComp₁,hcutComp₂,E₁,hE₁open,hE₁sphere,hE₁clock,hE₁arc,E₂,hE₂open,hE₂sphere,hE₂clock,hE₂arc,
    F₁,F₂,hF₁,hF₂,(fun _ => rfl),(fun _ => rfl),hTF₁,hTF₂,hF₁old,hF₂old,hF₁arc,hF₂arc,hF₁piece,hF₂piece,
    hSinter,hSunion,D₁,D₂,rfl,rfl,hD₁open,hD₂open,hD₁conn,hD₂conn,hD₁compact,hD₂compact,hD₁front,hD₂front,
    hD₁int,hD₂int,hD₁in,hD₂in,closure_mono hD₁in,closure_mono hD₂in,hDdis,hDinter,hDunion,hDopenFill,hDcomp₁,hDcomp₂,
    H₁,hH₁value,hH₁open,hH₁sphere,hH₁clock,?_,hpole₁,H₂,hH₂value,hH₂open,hH₂sphere,hH₂clock,?_,hpole₂⟩
  · intro t
    exact (hH₁clock _).trans (hF₁arc t)
  · intro t
    exact (hH₂clock _).trans (hF₂arc t)

end LinePackings
