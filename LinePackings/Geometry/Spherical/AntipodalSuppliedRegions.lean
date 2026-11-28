module

public import LinePackings.Geometry.Spherical.AntipodalPolygonDisks

/-! # Antipodes exchange the supplied original region and its exterior

The bounded component is identified with the supplied U from its actual
component characterization. The original S, circle and T remain fixed.
Auxiliary disk charts prove the set identity; no supplied chart is replaced.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem antipode_image_supplied_polygon_region {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (F : AddCircle (n : ℝ) → UnitSphere W) (T : UnitSphere W ≃ₜ OnePoint ℂ)
    (hTF : ∀ y, T (F y) = (c y : OnePoint ℂ))
    (U : Set ℂ) (hUne : U.Nonempty) (hUoff : U ⊆ (Set.range c)ᶜ)
    (hUbounded : Bornology.IsBounded U)
    (hUcomponent : ∀ y ∈ U, connectedComponentIn (Set.range c)ᶜ y = U)
    (S : Set (UnitSphere W)) (hSdef : S = T ⁻¹' ((↑) '' U))
    (b : AddCircle (n : ℝ)) (hhalf : ∀ y, F (y+b) = unitSphereAntipode (F y)) :
    unitSphereAntipode '' S = (closure S)ᶜ ∧
      unitSphereAntipode '' closure S = Sᶜ ∧
      ∀ z ∈ S, unitSphereAntipode z ∉ closure S := by
  obtain ⟨_α,_hα,_hgeneric,V,Vout,_hVform,_hOutform,_ho,_he,_hne,_hneOut,_hdis,_hcover,
    _hfV,_hfOut,hCompact,_hclV,_hclOut,_hInter,_hUnion,_hintV,_hintOut,_hconstant,_hConn,_hConnOut,
    _hPath,_hPathOut,_hNe,_hUnbounded,_hGerms,hComp,_hCompOut,hChar,_hCompRange,
    _B,_hBopen,_hBsphere,_hBclock,S₁,S₂,hS₁def,hS₂def,_hT₁,_hT₂,_hFinite,
    _hOpen₁,_hOpen₂,_hNe₁,_hNe₂,_hSDis,_hSCover,_hfS₁,_hfS₂,_hCompact₁,_hCompact₂,
    _hSInter,_hSUnion,hInterior,_hInterior₂,_hPoleIn,_hPoleOut,_hConn₁,_hConn₂,_hSNe,
    _hSComp₁,_hSComp₂,_hSCompRange,hAnti,_hAnti₂,_hAntiCl₁,_hAntiCl₂,_hCharts⟩ :=
    exists_antipodal_sphericalPolygon_clocked_disks hn c hc hseg F T hTF b hhalf
  obtain ⟨y,hy⟩ := hUne
  have hyV : y ∈ V := (hChar y (hUoff hy)).mp ((hUcomponent y hy).symm ▸ hUbounded)
  have hVU : V = U := (hComp y hyV).symm.trans (hUcomponent y hy)
  have hCompactU : IsCompact (closure U) := by simpa only [hVU] using hCompact
  have hS₁ : S₁ = S := by rw [hS₁def,hVU,← hSdef]
  have hInteriorS : interior (closure S) = S := by simpa only [hS₁] using hInterior
  have hKclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure U) :=
    (hCompactU.image OnePoint.continuous_coe).isClosed
  have hclImage : closure (((↑) : ℂ → OnePoint ℂ) '' U) = ((↑) '' closure U) := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hKclosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hclS : closure S = T ⁻¹' ((↑) '' closure U) := by rw [hSdef,← T.preimage_closure,hclImage]
  have hS₂ : S₂ = (closure S)ᶜ := by rw [hS₂def,hVU,← hclS]
  have hAntiS : unitSphereAntipode '' S = S₂ := by simpa only [hS₁] using hAnti
  have hFirst : unitSphereAntipode '' S = (closure S)ᶜ := hAntiS.trans hS₂
  refine ⟨hFirst,?_,?_⟩
  · rw [unitSphereAntipode.image_closure,hFirst,closure_compl,hInteriorS]
  · intro z hz
    change unitSphereAntipode z ∈ (closure S)ᶜ
    rw [← hFirst]
    exact Set.mem_image_of_mem unitSphereAntipode hz

end LinePackings
