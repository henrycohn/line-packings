module

public import LinePackings.Geometry.Topology.MarkedArcSplits
public import LinePackings.Geometry.Topology.PolygonBoundedDiskCharts
public import LinePackings.Geometry.Topology.FilledRegionUnions

/-! # The two actual filled disks cut by a proper marked polygonal arc

Only the original polygon and the proper embedded polygonal arc are given.
Both complete child boundaries and both entire clocked disk charts are
constructed. Their interiors are exactly the two components left after the
whole arc is removed; their closures meet in that entire arc and fill the
original bounded disk. Every old and closing parameter is retained.
-/

public section

namespace LinePackings

theorem exists_clocked_polygon_arc_cut {n l : ℕ} (hn : 3 ≤ n) (hl : 0 < l)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (j k : Fin n) (A : unitInterval → ℂ) (hA : Topology.IsClosedEmbedding A)
    (hA0 : A 0 = c (cyclicIntervalPoint j 0)) (hA1 : A 1 = c (cyclicIntervalPoint k 0))
    (hAseg : ∀ i : Fin l, Set.range (fun t : unitInterval => A (arcIntervalPoint hl i t)) =
      segment ℝ (A (arcIntervalPoint hl i 0)) (A (arcIntervalPoint hl i 1)))
    (hproper : ∀ t, t ≠ 0 → t ≠ 1 → A t ∉ Set.range c ∧
      Bornology.IsBounded (connectedComponentIn (Set.range c)ᶜ (A t))) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ IsConnected U ∧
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
      ∀ t : unitInterval, (E₂ (standardDiskBoundaryPoint ((q+l : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by omega : 0 < q+l)))
        (((q : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((q+l : ℕ) : ℝ)))).val = A t := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  have havoid (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : A t ∉ Set.range c :=
    (hproper t ht0 ht1).1
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,
    hcompact,hcompU,hcompV,hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,
    hne,hVunbounded,hgerms,hcomponentU,hcomponentV,hcharacterization,hcomponentRange,E,hEopen,hEsphere,hEclock⟩ :=
    exists_cyclicPolygon_clocked_bounded_disk hn c hc hseg
  have hAinside (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : A t ∈ U :=
    (hcharacterization (A t) (havoid t ht0 ht1)).mp (hproper t ht0 ht1).2
  have hAcl : Set.range A ⊆ closure U := by
    rintro z ⟨t,rfl⟩
    by_cases ht0 : t = 0
    · rw [ht0,hA0]
      exact frontier_subset_closure (hfU.symm ▸ Set.mem_range_self (cyclicIntervalPoint j 0))
    · by_cases ht1 : t = 1
      · rw [ht1,hA1]
        exact frontier_subset_closure (hfU.symm ▸ Set.mem_range_self (cyclicIntervalPoint k 0))
      · exact subset_closure (hAinside t ht0 ht1)
  obtain ⟨m,q,hmdist,hsum,hm,hq,hml,hql,F,G,hF,hG,hFleft,hGleft,hFclose,hGclose,
    hFpiece,hGpiece,hFseg,hGseg,hFrange,hGrange,hCinter,hCunion,hAinter,hreverse,hwitness⟩ :=
    exists_marked_arc_split hn hl c hc hseg j k A hA hA0 hA1 hAseg havoid
  obtain ⟨α₁,ha₁,hg₁,U₁,V₁,hUF₁,hVF₁,ho₁,he₁,hu₁,hv₁,hd₁,hcover₁,hf₁,hgfront₁,
    hcompact₁,hclU₁,hclV₁,hinter₁,hunion₁,hintU₁,hintV₁,hconstant₁,hCU₁,hCV₁,hPU₁,hPV₁,
    hne₁,hVU₁,hgerms₁,hcomponentU₁,hcomponentV₁,hchar₁,hcompRange₁,E₁,hE₁open,hE₁sphere,hE₁clock⟩ :=
    exists_cyclicPolygon_clocked_bounded_disk hml F hF hFseg
  obtain ⟨α₂,ha₂,hg₂,U₂,V₂,hUF₂,hVF₂,ho₂,he₂,hu₂,hv₂,hd₂,hcover₂,hf₂,hgfront₂,
    hcompact₂,hclU₂,hclV₂,hinter₂,hunion₂,hintU₂,hintV₂,hconstant₂,hCU₂,hCV₂,hPU₂,hPV₂,
    hne₂,hVU₂,hgerms₂,hcomponentU₂,hcomponentV₂,hchar₂,hcompRange₂,E₂,hE₂open,hE₂sphere,hE₂clock⟩ :=
    exists_cyclicPolygon_clocked_bounded_disk hql G hG hGseg
  have hcurve₁ : Set.range F ⊆ Set.range c ∪ Set.range A := by
    intro x hx
    exact hCunion ▸ Or.inl hx
  have hcurve₂ : Set.range G ⊆ Set.range c ∪ Set.range A := by
    intro x hx
    exact hCunion ▸ Or.inr hx
  obtain ⟨hVV₁,hU₁U,hcl₁⟩ := child_region_inside_parent hu hcompU hcompV hCV.isPreconnected
    hVunbounded hcurve₁ hAcl hcover₁ hclV₁ (hcompact₁.isBounded.subset subset_closure) hcomponentU₁
  obtain ⟨hVV₂,hU₂U,hcl₂⟩ := child_region_inside_parent hu hcompU hcompV hCV.isPreconnected
    hVunbounded hcurve₂ hAcl hcover₂ hclV₂ (hcompact₂.isBounded.subset subset_closure) hcomponentU₂
  have hchildDis := bounded_child_regions_disjoint hu hU₁U hU₂U hCunion hCinter hcover₁ hcover₂
    ho₂ he₂ hd₂ hCU₁.isPreconnected hf₁ hf₂ hwitness
  have hclosedInter := closure_inter_of_disjoint_open_frontiers ho₁ ho₂ hchildDis hf₁ hf₂ hCinter
  have hshared := shared_boundary_interior_closed_union hml F hF.injective hFseg ho hu hfU hAcl
    hCunion hCinter ho₁ he₁ hd₁ hcover₁ hf₁ hgfront₁ ho₂ he₂ hd₂ hcover₂ hf₂ hgfront₂ hchildDis
  have hclosedUnion := closed_child_union_fills_parent ho hCU.isPreconnected hfU ho₁ hu₁ hU₁U hU₂U
    hf₁ hf₂ hCunion hshared
  have hparentOff {x : ℂ} (hx : x ∈ U) : x ∉ Set.range c := by
    have h : x ∈ U ∪ V := Or.inl hx
    rw [hu] at h
    exact h
  have hchildOff₁ {x : ℂ} (hx : x ∈ U₁) : x ∉ Set.range F := by
    have h : x ∈ U₁ ∪ V₁ := Or.inl hx
    rw [hcover₁] at h
    exact h
  have hchildOff₂ {x : ℂ} (hx : x ∈ U₂) : x ∉ Set.range G := by
    have h : x ∈ U₂ ∪ V₂ := Or.inl hx
    rw [hcover₂] at h
    exact h
  have hopenFill : U₁ ∪ U₂ = U \ Set.range A := by
    ext x
    constructor
    · rintro (hx₁ | hx₂)
      · exact ⟨hU₁U hx₁,fun h => hchildOff₁ hx₁ (((hCinter.symm ▸ h) : x ∈ Set.range F ∩ Set.range G).1)⟩
      · exact ⟨hU₂U hx₂,fun h => hchildOff₂ hx₂ (((hCinter.symm ▸ h) : x ∈ Set.range F ∩ Set.range G).2)⟩
    · rintro ⟨hx,hxA⟩
      have hcl := subset_closure hx
      rw [← hclosedUnion,closure_eq_self_union_frontier U₁,closure_eq_self_union_frontier U₂,hf₁,hf₂] at hcl
      rcases hcl with (hx₁ | hxF) | (hx₂ | hxG)
      · exact Or.inl hx₁
      · exact False.elim ((hcurve₁ hxF).elim (hparentOff hx) hxA)
      · exact Or.inr hx₂
      · exact False.elim ((hcurve₂ hxG).elim (hparentOff hx) hxA)
  have hcutComp₁ (x : ℂ) (hx : x ∈ U₁) : connectedComponentIn (U \ Set.range A) x = U₁ := by
    rw [← hopenFill]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint ho₁ ho₂ hchildDis hCU₁.isPreconnected hx
  have hcutComp₂ (x : ℂ) (hx : x ∈ U₂) : connectedComponentIn (U \ Set.range A) x = U₂ := by
    rw [← hopenFill,Set.union_comm]
    exact connectedComponentIn_union_eq_of_isOpen_disjoint ho₂ ho₁ hchildDis.symm hCU₂.isPreconnected hx
  refine ⟨U,ho,hU,hCU,hcompact,hfU,hintU,hcomponentU,hcharacterization,hAinside,hAcl,E,hEopen,hEsphere,hEclock,
    m,q,hmdist,hsum,hm,hq,hml,hql,F,G,hF,hG,hFleft,hGleft,hFclose,hGclose,
    hFpiece,hGpiece,hFseg,hGseg,hFrange,hGrange,hCinter,hCunion,hAinter,hreverse,hwitness,
    U₁,U₂,ho₁,ho₂,hu₁,hu₂,hCU₁,hCU₂,hcompact₁,hcompact₂,hf₁,hf₂,hintU₁,hintU₂,
    hcomponentU₁,hcomponentU₂,hchar₁,hchar₂,hU₁U,hU₂U,hcl₁,hcl₂,hchildDis,hclosedInter,hclosedUnion,hopenFill,
    hcutComp₁,hcutComp₂,E₁,hE₁open,hE₁sphere,hE₁clock,?_,E₂,hE₂open,hE₂sphere,hE₂clock,?_⟩
  · intro t
    exact (hE₁clock _).trans (hFclose t)
  · intro t
    exact (hE₂clock _).trans (hGclose t)

end LinePackings
