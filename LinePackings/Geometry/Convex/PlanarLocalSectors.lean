module

public import LinePackings.Geometry.Topology.TriangleCornerBarriers
public import Mathlib.Analysis.Convex.PathConnected

/-! # The two actual sides of a straight or noncollinear planar corner

The square is a literal product of open intervals. A bent corner has a
positive-quadrant side and a reflex side, the latter covered by two convex
half-squares with nonempty overlap. A straight corner has two half-squares.
-/

public section

namespace LinePackings

/-- The open coordinate square of radius `r` centered at the origin. -/
@[expose] def planeSquare (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r

theorem planeSquare_eq_ball (r : ℝ) : planeSquare r = Metric.ball 0 r := by
  ext z
  simp only [planeSquare,Set.mem_prod,Set.mem_Ioo,Metric.mem_ball,dist_zero_right,
    Prod.norm_def,Real.norm_eq_abs,max_lt_iff,abs_lt]

theorem isOpen_planeSquare (r : ℝ) : IsOpen (planeSquare r) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem convex_planeSquare (r : ℝ) : Convex ℝ (planeSquare r) :=
  (convex_Ioo (-r) r).prod (convex_Ioo (-r) r)

theorem zero_mem_planeSquare {r : ℝ} (hr : 0 < r) : (0 : ℝ × ℝ) ∈ planeSquare r :=
  ⟨⟨neg_neg_iff_pos.mpr hr,hr⟩,⟨neg_neg_iff_pos.mpr hr,hr⟩⟩

theorem planeSquare_corner_sides {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let S := planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}
    let T := planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0}
    IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧ Disjoint S T ∧
      planeSquare r \ (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) = S ∪ T := by
  dsimp only
  have hp : (r/2,r/2) ∈ planeSquare r := by
    change (-r < r/2 ∧ r/2 < r) ∧ (-r < r/2 ∧ r/2 < r)
    constructor <;> constructor <;> linarith only [hr]
  have hn : (-r/2,-r/2) ∈ planeSquare r := by
    change (-r < -r/2 ∧ -r/2 < r) ∧ (-r < -r/2 ∧ -r/2 < r)
    constructor <;> constructor <;> linarith only [hr]
  have hpos : IsPathConnected (planeSquare r ∩ {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}) :=
    ((convex_planeSquare r).inter
      (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)))).isPathConnected
      ⟨(r/2,r/2),hp,half_pos hr,half_pos hr⟩
  have hnegX : IsPathConnected (planeSquare r ∩ {z : ℝ × ℝ | z.1 < 0}) :=
    ((convex_planeSquare r).inter
      ((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))).isPathConnected
      ⟨(-r/2,-r/2),hn,by change -r/2 < 0; linarith only [hr]⟩
  have hnegY : IsPathConnected (planeSquare r ∩ {z : ℝ × ℝ | z.2 < 0}) :=
    ((convex_planeSquare r).inter
      ((convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPathConnected
      ⟨(-r/2,-r/2),hn,by change -r/2 < 0; linarith only [hr]⟩
  have hneg : IsPathConnected (planeSquare r ∩ {z : ℝ × ℝ | z.1 < 0 ∨ z.2 < 0}) := by
    have hu : planeSquare r ∩ {z : ℝ × ℝ | z.1 < 0 ∨ z.2 < 0} =
        (planeSquare r ∩ {z | z.1 < 0}) ∪ (planeSquare r ∩ {z | z.2 < 0}) := by
      ext z; exact and_or_left
    rw [hu]
    exact hnegX.union hnegY ⟨(-r/2,-r/2),⟨hn,by change -r/2 < 0; linarith only [hr]⟩,
      ⟨hn,by change -r/2 < 0; linarith only [hr]⟩⟩
  refine ⟨(isOpen_planeSquare r).inter ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)),
    (isOpen_planeSquare r).inter ((isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_snd continuous_const)),hpos,hneg,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨_,hx,hy⟩ ⟨_,hneg⟩
    exact hneg.elim (not_lt_of_gt hx) (not_lt_of_gt hy)
  · ext z
    constructor
    · rintro ⟨hz,hnot⟩
      by_cases hx : z.1 < 0
      · exact Or.inr ⟨hz,Or.inl hx⟩
      by_cases hy : z.2 < 0
      · exact Or.inr ⟨hz,Or.inr hy⟩
      have hx0 : 0 ≤ z.1 := le_of_not_gt hx
      have hy0 : 0 ≤ z.2 := le_of_not_gt hy
      have hx1 : z.1 ≤ 1 := hz.1.2.le.trans hr1
      have hy1 : z.2 ≤ 1 := hz.2.2.le.trans hr1
      have hxne : z.1 ≠ 0 := fun h => hnot (Or.inr
        ((mem_vertical_corner_segment_iff z).mpr ⟨hy0,hy1,h⟩))
      have hyne : z.2 ≠ 0 := fun h => hnot (Or.inl
        ((mem_horizontal_corner_segment_iff z).mpr ⟨hx0,hx1,h⟩))
      exact Or.inl ⟨hz,lt_of_le_of_ne hx0 hxne.symm,lt_of_le_of_ne hy0 hyne.symm⟩
    · rintro (⟨hz,hx,hy⟩ | ⟨hz,hneg⟩)
      · refine ⟨hz,?_⟩
        rintro (hmem | hmem)
        · exact (ne_of_gt hy) ((mem_horizontal_corner_segment_iff z).mp hmem).2.2
        · exact (ne_of_gt hx) ((mem_vertical_corner_segment_iff z).mp hmem).2.2
      · refine ⟨hz,?_⟩
        rintro (hmem | hmem)
        · obtain ⟨hx,_,hy⟩ := (mem_horizontal_corner_segment_iff z).mp hmem
          rcases hneg with hneg | hneg
          · exact not_lt_of_ge hx hneg
          · exact (ne_of_lt hneg) hy
        · obtain ⟨hy,_,hx⟩ := (mem_vertical_corner_segment_iff z).mp hmem
          rcases hneg with hneg | hneg
          · exact (ne_of_lt hneg) hx
          · exact not_lt_of_ge hy hneg

theorem planeSquare_line_sides {r l u : ℝ} (hr : 0 < r)
    (hl : r ≤ -l) (hu : r ≤ u) :
    let S := planeSquare r ∩ {z | 0 < z.2}
    let T := planeSquare r ∩ {z | z.2 < 0}
    IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧ Disjoint S T ∧
      planeSquare r \ segment ℝ (l,0) (u,0) = S ∪ T := by
  dsimp only
  have hlU : l ≤ u := by linarith only [hr,hl,hu]
  have hp : (0,r/2) ∈ planeSquare r := by
    change (-r < 0 ∧ 0 < r) ∧ (-r < r/2 ∧ r/2 < r)
    constructor <;> constructor <;> linarith only [hr]
  have hn : (0,-r/2) ∈ planeSquare r := by
    change (-r < 0 ∧ 0 < r) ∧ (-r < -r/2 ∧ -r/2 < r)
    constructor <;> constructor <;> linarith only [hr]
  have hmem (z : ℝ × ℝ) (hz : z ∈ planeSquare r) :
      z ∈ segment ℝ (l,0) (u,0) ↔ z.2 = 0 := by
    rw [← Prod.image_mk_segment_left,segment_eq_Icc hlU]
    constructor
    · rintro ⟨x,_,rfl⟩; rfl
    · intro hzero
      refine ⟨z.1,⟨?_,?_⟩,Prod.ext rfl hzero.symm⟩
      · linarith only [hz.1.1,hl]
      · exact hz.1.2.le.trans hu
  refine ⟨(isOpen_planeSquare r).inter (isOpen_lt continuous_const continuous_snd),
    (isOpen_planeSquare r).inter (isOpen_lt continuous_snd continuous_const),
    ((convex_planeSquare r).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ ℝ ℝ))).isPathConnected ⟨(0,r/2),hp,half_pos hr⟩,
    ((convex_planeSquare r).inter ((convex_Iio (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ ℝ ℝ))).isPathConnected ⟨(0,-r/2),hn,by change -r/2 < 0; linarith only [hr]⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨_,hpos⟩ ⟨_,hneg⟩
    change 0 < z.2 at hpos
    change z.2 < 0 at hneg
    exact not_lt_of_gt hpos hneg
  · ext z
    constructor
    · rintro ⟨hz,hnot⟩
      have hne : z.2 ≠ 0 := fun h => hnot ((hmem z hz).mpr h)
      exact (lt_or_gt_of_ne hne).elim (fun h => Or.inr ⟨hz,h⟩) (fun h => Or.inl ⟨hz,h⟩)
    · rintro (⟨hz,hpos⟩ | ⟨hz,hneg⟩)
      · exact ⟨hz,fun h => (ne_of_gt hpos) ((hmem z hz).mp h)⟩
      · exact ⟨hz,fun h => (ne_of_lt hneg) ((hmem z hz).mp h)⟩

end LinePackings
