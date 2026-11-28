module

public import LinePackings.Geometry.Topology.CyclicPolygons
public import LinePackings.Geometry.Topology.CyclicOrderTools
public import LinePackings.Geometry.SimpleCornerNeighborhoods

/-! # Actual two-sided neighborhoods at every point of the marked polygon

The finite closed union of nonincident edges is excluded before the square
neighborhood is chosen. The remaining trace is exactly the two incident
segments, including at a straight mark. Interior edge points use a genuine
straight split of that same edge. Every neighborhood is constructed from
the original curve and its whole closed edge images.
-/

public section

namespace LinePackings

private theorem compact_complex_segment (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  apply isCompact_Icc.image
  change Continuous (fun t : ℝ => AffineMap.lineMap a b t)
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private theorem segment_split_at {a z b : ℂ} (hz : z ∈ segment ℝ a b) :
    segment ℝ z a ∪ segment ℝ z b = segment ℝ a b := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨θ,hθ,hz⟩ := hz
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap a b
  have hleft : f '' Set.Icc 0 θ = segment ℝ a z := by
    rw [← segment_eq_Icc hθ.1,image_segment]
    change segment ℝ (AffineMap.lineMap a b 0) (AffineMap.lineMap a b θ) = _
    rw [AffineMap.lineMap_apply_zero,hz]
  have hright : f '' Set.Icc θ 1 = segment ℝ z b := by
    rw [← segment_eq_Icc hθ.2,image_segment]
    change segment ℝ (AffineMap.lineMap a b θ) (AffineMap.lineMap a b 1) = _
    rw [hz,AffineMap.lineMap_apply_one]
  rw [segment_symm ℝ z a,← hleft,← hright,← Set.image_union,
    Set.Icc_union_Icc_eq_Icc hθ.1 hθ.2]
  exact (segment_eq_image_lineMap ℝ a b).symm

private theorem sdiff_eq_of_local_trace {W B C : Set ℂ}
    (h : ∀ x ∈ W, x ∈ B ↔ x ∈ C) : W \ B = W \ C := by
  ext x
  constructor
  · rintro ⟨hx,hnot⟩; exact ⟨hx,fun hc => hnot ((h x hx).mpr hc)⟩
  · rintro ⟨hx,hnot⟩; exact ⟨hx,fun hb => hnot ((h x hx).mp hb)⟩

theorem exists_cyclicPolygon_local_sides {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ) (hc : Function.Injective c)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (z : ℂ) (hz : z ∈ Set.range c) (N : Set ℂ) (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ W S T : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧
      IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S T ∧ W \ Set.range c = S ∪ T := by
  let v := cyclicPolygon c
  have hboundary : Set.range c = ⋃ i, segment ℝ (v i) (v (finRotate n i)) := by
    rw [← cyclicPolygon_boundary (by omega : 0 < n) c hseg]
    change (⋃ i, (cyclicPolygon c).edgeSet ℝ i) = _
    simp_rw [cyclicPolygon_edgeSet]
    rfl
  have hvertex (i j : Fin n) : v j ∈ segment ℝ (v i) (v (finRotate n i)) ↔
      j = i ∨ j = finRotate n i := by
    have h := cyclicPolygon_vertex_mem_edge_iff c hc hseg i j
    rw [cyclicPolygon_edgeSet] at h
    exact h
  by_cases hmark : ∃ i, z = v i
  · obtain ⟨i,rfl⟩ := hmark
    let p := (finRotate n).symm i
    have hnext : finRotate n p = i := (finRotate n).apply_symm_apply i
    have hpi : p ≠ i := by
      intro h
      have heq := congrArg (finRotate n) h
      rw [(finRotate n).apply_symm_apply] at heq
      exact finRotate_ne_self_of_two_le (by omega) i heq.symm
    have hqi : finRotate n i ≠ i := finRotate_ne_self_of_two_le (by omega) i
    have hpq : p ≠ finRotate n i := by
      intro h
      have heq := (congrArg (finRotate n) h).symm.trans hnext
      exact finRotate_twice_ne_self_of_three_le hn i heq
    have ha : v p ∉ segment ℝ (v i) (v (finRotate n i)) :=
      fun h => ((hvertex i p).mp h).elim hpi hpq
    have hb : v (finRotate n i) ∉ segment ℝ (v i) (v p) := by
      intro h
      have hm : v (finRotate n i) ∈ segment ℝ (v p) (v (finRotate n p)) := by
        rw [hnext,segment_symm]; exact h
      exact ((hvertex p (finRotate n i)).mp hm).elim hpq.symm (hnext ▸ hqi)
    let J := {j : Fin n // j ≠ i ∧ j ≠ p}
    let K : Set ℂ := ⋃ j : J, segment ℝ (v j.val) (v (finRotate n j.val))
    have hK : IsClosed K := (isCompact_iUnion (fun j : J =>
      compact_complex_segment (v j.val) (v (finRotate n j.val)))).isClosed
    have hiK : v i ∉ K := by
      intro hm
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      rcases (hvertex j.val i).mp hj with heq | heq
      · exact j.property.1 heq.symm
      · exact j.property.2 ((finRotate n).injective (heq.symm.trans hnext.symm))
    obtain ⟨W,S,T,hW,hiW,hWN,hS,hT,hSp,hTp,hdis,hcover⟩ :=
      exists_simple_corner_local_sides (v p) (v i) (v (finRotate n i)) ha hb
        (N ∩ Kᶜ) (hN.inter hK.isOpen_compl) ⟨hzN,hiK⟩
    have htrace (x : ℂ) (hxW : x ∈ W) : x ∈ Set.range c ↔
        x ∈ segment ℝ (v i) (v p) ∪ segment ℝ (v i) (v (finRotate n i)) := by
      rw [hboundary]
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        by_cases hji : j = i
        · subst j; exact Or.inr hj
        by_cases hjp : j = p
        · subst j; left; rw [hnext,segment_symm] at hj; exact hj
        · exact False.elim ((hWN hxW).2 (Set.mem_iUnion.mpr ⟨⟨j,hji,hjp⟩,hj⟩))
      · rintro (hx | hx)
        · refine Set.mem_iUnion.mpr ⟨p,?_⟩
          rw [hnext,segment_symm]; exact hx
        · exact Set.mem_iUnion.mpr ⟨i,hx⟩
    exact ⟨W,S,T,hW,hiW,(fun _ hx => (hWN hx).1),hS,hT,hSp,hTp,hdis,
      (sdiff_eq_of_local_trace htrace).trans hcover⟩
  · have hnotV (i : Fin n) : z ≠ v i := fun h => hmark ⟨i,h⟩
    obtain ⟨i,hzi⟩ := Set.mem_iUnion.mp (hboundary ▸ hz)
    have hzo : z ∈ openSegment ℝ (v i) (v (finRotate n i)) :=
      mem_openSegment_of_ne_left_right (hnotV i).symm (hnotV _).symm hzi
    have hbtw : Sbtw ℝ (v i) z (v (finRotate n i)) :=
      ⟨mem_segment_iff_wbtw.mp hzi,hnotV i,hnotV _⟩
    have ha : v i ∉ segment ℝ z (v (finRotate n i)) :=
      fun h => hbtw.not_swap_left (mem_segment_iff_wbtw.mp h)
    have hb : v (finRotate n i) ∉ segment ℝ z (v i) :=
      fun h => hbtw.not_swap_right (mem_segment_iff_wbtw.mp (segment_symm ℝ z (v i) ▸ h))
    let J := {j : Fin n // j ≠ i}
    let K : Set ℂ := ⋃ j : J, segment ℝ (v j.val) (v (finRotate n j.val))
    have hK : IsClosed K := (isCompact_iUnion (fun j : J =>
      compact_complex_segment (v j.val) (v (finRotate n j.val)))).isClosed
    have hzK : z ∉ K := by
      intro hm
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
      have hd := cyclicPolygon_openEdge_disjoint_edge (by omega : 2 ≤ n) c hc hseg i j.val
        j.property.symm
      rw [cyclicPolygon_edgeSet] at hd
      exact Set.disjoint_left.mp hd hzo hj
    obtain ⟨W,S,T,hW,hzW,hWN,hS,hT,hSp,hTp,hdis,hcover⟩ :=
      exists_simple_corner_local_sides (v i) z (v (finRotate n i)) ha hb
        (N ∩ Kᶜ) (hN.inter hK.isOpen_compl) ⟨hzN,hzK⟩
    have htrace (x : ℂ) (hxW : x ∈ W) : x ∈ Set.range c ↔
        x ∈ segment ℝ z (v i) ∪ segment ℝ z (v (finRotate n i)) := by
      rw [segment_split_at hzi,hboundary]
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
        by_cases hji : j = i
        · subst j; exact hj
        · exact False.elim ((hWN hxW).2 (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩))
      · intro hx; exact Set.mem_iUnion.mpr ⟨i,hx⟩
    exact ⟨W,S,T,hW,hzW,(fun _ hx => (hWN hx).1),hS,hT,hSp,hTp,hdis,
      (sdiff_eq_of_local_trace htrace).trans hcover⟩

end LinePackings
