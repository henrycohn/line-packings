module

public import LinePackings.Geometry.Topology.FilledPolygonSplits

/-! # The actual smaller filled pieces used by the disk induction

All inputs are the original marked embedded straight curve. The full filled
split theorem constructs these same bounded components, proper smaller sizes,
complete old clocks and opposite closing intervals. No disk chart is assumed.
-/

public section

namespace LinePackings

theorem exists_marked_disk_induction_split {n : ℕ} (hn : 4 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0))) :
    ∃ U : Set ℂ, U.Nonempty ∧ IsCompact (closure U) ∧ U ⊆ (Set.range c)ᶜ ∧
      (∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U) ∧
    ∃ m q : ℕ, m+q = n ∧ 3 ≤ m+1 ∧ m+1 < n ∧ 3 ≤ q+1 ∧ q+1 < n ∧
    ∃ v : AddCircle (n : ℝ),
    ∃ c₁ : AddCircle ((m+1 : ℕ) : ℝ) → ℂ, ∃ c₂ : AddCircle ((q+1 : ℕ) : ℝ) → ℂ,
      Topology.IsClosedEmbedding c₁ ∧ Topology.IsClosedEmbedding c₂ ∧
      (∀ i, Set.range (fun t : unitInterval => c₁ (cyclicIntervalPoint i t)) =
        segment ℝ (c₁ (cyclicIntervalPoint i 0)) (c₁ (cyclicIntervalPoint (finRotate (m+1) i) 0))) ∧
      (∀ i, Set.range (fun t : unitInterval => c₂ (cyclicIntervalPoint i t)) =
        segment ℝ (c₂ (cyclicIntervalPoint i 0)) (c₂ (cyclicIntervalPoint (finRotate (q+1) i) 0))) ∧
      (∀ x ∈ Set.Icc 0 (m : ℝ), c₁ (x : AddCircle ((m+1 : ℕ) : ℝ)) = c ((x : AddCircle (n : ℝ))+v)) ∧
      (∀ x ∈ Set.Icc 0 (q : ℝ), c₂ (x : AddCircle ((q+1 : ℕ) : ℝ)) =
        c (((x+(m : ℝ) : ℝ) : AddCircle (n : ℝ))+v)) ∧
      (∀ t : unitInterval, c₁ (cyclicIntervalPoint (Fin.last m) t) =
        c₂ (cyclicIntervalPoint (Fin.last q) (unitInterval.symm t))) ∧
    ∃ U₁ U₂ : Set ℂ,
      (∀ x ∈ U₁, connectedComponentIn (Set.range c₁)ᶜ x = U₁) ∧
      (∀ x, x ∉ Set.range c₁ →
        (Bornology.IsBounded (connectedComponentIn (Set.range c₁)ᶜ x) ↔ x ∈ U₁)) ∧
      (∀ x ∈ U₂, connectedComponentIn (Set.range c₂)ᶜ x = U₂) ∧
      (∀ x, x ∉ Set.range c₂ →
        (Bornology.IsBounded (connectedComponentIn (Set.range c₂)ᶜ x) ↔ x ∈ U₂)) ∧
      closure U₁ ∩ closure U₂ = Set.range (fun t : unitInterval => c₁ (cyclicIntervalPoint (Fin.last m) t)) ∧
      closure U₁ ∪ closure U₂ = closure U := by
  change let conclusion : Prop := _; conclusion
  intro conclusion
  obtain ⟨α,hα,hgeneric,U,V,hUform,hVform,ho,he,hU,hV,hd,hu,hfU,hfV,hcompact,hcompU,hcompV,
    hinter,hunion,hintU,hintV,hconstant,hCU,hCV,hPU,hPV,hne,hVunbounded,hgerms,hcomponentU,
    hcomponentV,hcharacterization,hcomponentRange,f,i,hfgeneric,hmin,hi,A,hAo,hAa,hAb,j,k,hjk,
    hnextjk,hnextkj,hdis,hsub,hpos,havoid,hkind,hinside,m,q,hmdist,hsum,hmlo,hmlt,hqlo,hqlt,c₁,
    c₂,hc₁,hc₂,hC₁old,hC₂old,hC₁close,hC₂close,hC₁seg,hC₂seg,hC₁vertex,hC₂vertex,hC₁range,
    hC₂range,hCinter,hCunion,hVinter,hVunion,hreverse,hDinter,α₁,ha₁,hg₁,U₁,V₁,hUF₁,hVF₁,ho₁,
    he₁,hu₁,hv₁,hd₁,hcover₁,hf₁,hgfront₁,hcompact₁,hclU₁,hclV₁,hinter₁,hunion₁,hintU₁,hintV₁,
    hconstant₁,hCU₁,hCV₁,hPU₁,hPV₁,hne₁,hVU₁,hgerms₁,hcomponentU₁,hcomponentV₁,hchar₁,
    hcompRange₁,α₂,ha₂,hg₂,U₂,V₂,hUF₂,hVF₂,ho₂,he₂,hu₂,hv₂,hd₂,hcover₂,hf₂,hgfront₂,hcompact₂,
    hclU₂,hclV₂,hinter₂,hunion₂,hintU₂,hintV₂,hconstant₂,hCU₂,hCV₂,hPU₂,hPV₂,hne₂,hVU₂,hgerms₂,
    hcomponentU₂,hcomponentV₂,hchar₂,hcompRange₂,hVparent,hU₁U,hU₂U,hclosed₁,hclosed₂,
    hchildDis,hclosedInter,hclosedUnion,hfilledInterior,hopenFill⟩ :=
    exists_filled_marked_polygon_split hn c hc hseg
  have hUoff : U ⊆ (Set.range c)ᶜ := by
    intro x hx
    have hm : x ∈ U ∪ V := Or.inl hx
    rw [hu] at hm
    exact hm
  have hK : cyclicIntervalPoint k 0 = ((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 := by
    rw [hmdist]
    exact cyclicIntervalPoint_cyclicIndexDistance j k
  have hright : ∀ x ∈ Set.Icc 0 (q : ℝ), c₂ (x : AddCircle ((q+1 : ℕ) : ℝ)) =
      c (((x+(m : ℝ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by
    intro x hx
    rw [hC₂old x hx,hK,AddCircle.coe_add,add_assoc]
  have htrace : Set.range (fun t : unitInterval => c₁ (cyclicIntervalPoint (Fin.last m) t)) =
      segment ℝ (cyclicPolygon c j) (cyclicPolygon c k) := by
    rw [show (fun t : unitInterval => c₁ (cyclicIntervalPoint (Fin.last m) t)) =
      (fun t : unitInterval => AffineMap.lineMap (cyclicPolygon c k) (cyclicPolygon c j) (t : ℝ))
      from funext hC₁close,range_lineMap_unitInterval,segment_symm]
  exact ⟨U,hU,hcompact,hUoff,hcomponentU,m,q,hsum,hmlo,hmlt,hqlo,hqlt,
    cyclicIntervalPoint j 0,c₁,c₂,hc₁,hc₂,hC₁seg,hC₂seg,hC₁old,hright,hreverse,
    U₁,U₂,hcomponentU₁,hchar₁,hcomponentU₂,hchar₂,hclosedInter.trans htrace.symm,hclosedUnion⟩

end LinePackings
