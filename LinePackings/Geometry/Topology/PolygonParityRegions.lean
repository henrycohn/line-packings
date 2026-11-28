module

public import LinePackings.Geometry.Topology.PolygonRayParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Bounded

/-! # The actual open bounded odd-parity region

These are literal fibers of the ray count on the complement of the entire
edge union. The parity vanishes outside the vertex rectangle, on all four
sides. In particular the odd region is bounded; connectedness and disk
charts are separate proof obligations.
-/

public section

namespace LinePackings

open Filter Topology

/-- The odd ray-count fiber off the complete marked polygon boundary. -/
@[expose] noncomputable def polygonOddRegion {n : ℕ} (v : Fin n → ℂ) : Set ℂ :=
  {z | z ∉ ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧ polygonRayParity v z = 1}

/-- The even ray-count fiber off the complete marked polygon boundary. -/
@[expose] noncomputable def polygonEvenRegion {n : ℕ} (v : Fin n → ℂ) : Set ℂ :=
  {z | z ∉ ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧ polygonRayParity v z = 0}

theorem polygonRayParity_eq_count {n : ℕ} (v : Fin n → ℂ) (z : ℂ) :
    polygonRayParity v z = ((Finset.univ.filter (fun i =>
      (((v i).im ≤ z.im ∧ z.im < (v (finRotate n i)).im) ∨
        ((v (finRotate n i)).im ≤ z.im ∧ z.im < (v i).im)) ∧
      z.re < rayAbscissa (v i) (v (finRotate n i)) z.im)).card : ZMod 2) := by
  classical
  simp_rw [polygonRayParity,edgeRayParity_eq_ite]
  exact Finset.sum_boole _ _

theorem isCompact_polygon_edge_union {n : ℕ} (v : Fin n → ℂ) :
    IsCompact (⋃ i, segment ℝ (v i) (v (finRotate n i))) := by
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image_lineMap]
  apply isCompact_Icc.image
  change Continuous (fun t : ℝ => AffineMap.lineMap (v i) (v (finRotate n i)) t)
  simp only [AffineMap.lineMap_apply_module]
  exact ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem polygonRayParity_isLocallyConstant {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im)) :
    IsLocallyConstant (fun z : {z : ℂ // z ∉ ⋃ i, segment ℝ (v i) (v (finRotate n i))} =>
      polygonRayParity v z.val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  exact continuous_subtype_val.continuousAt.eventually
    (polygonRayParity_eventually_eq hn v hgeneric z.property)

theorem isOpen_polygonRayParity_fiber {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im)) (k : ZMod 2) :
    IsOpen {z | z ∉ ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧ polygonRayParity v z = k} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hk⟩
  filter_upwards [((isCompact_polygon_edge_union v).isClosed.isOpen_compl.mem_nhds hz),
    polygonRayParity_eventually_eq hn v hgeneric hz] with w hw heq
  exact ⟨hw,heq.trans hk⟩

theorem isOpen_polygonOddRegion {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im)) : IsOpen (polygonOddRegion v) :=
  isOpen_polygonRayParity_fiber hn v hgeneric 1

theorem isOpen_polygonEvenRegion {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im)) : IsOpen (polygonEvenRegion v) :=
  isOpen_polygonRayParity_fiber hn v hgeneric 0

theorem polygonOddRegion_disjoint_even {n : ℕ} (v : Fin n → ℂ) :
    Disjoint (polygonOddRegion v) (polygonEvenRegion v) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,ho⟩ ⟨_,he⟩
  exact one_ne_zero (ho.symm.trans he)

theorem polygonOddRegion_union_even {n : ℕ} (v : Fin n → ℂ) :
    polygonOddRegion v ∪ polygonEvenRegion v =
      (⋃ i, segment ℝ (v i) (v (finRotate n i)))ᶜ := by
  ext z
  constructor
  · rintro (⟨hz,_⟩ | ⟨hz,_⟩) <;> exact hz
  · intro hz
    have hval : polygonRayParity v z = 0 ∨ polygonRayParity v z = 1 := by
      have h := (polygonRayParity v z).val_lt
      rcases (by omega : (polygonRayParity v z).val = 0 ∨ (polygonRayParity v z).val = 1) with h0 | h1
      · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
      · exact Or.inr ((ZMod.val_eq_one (by decide) _).mp h1)
    exact hval.elim (fun h => Or.inr ⟨hz,h⟩) (fun h => Or.inl ⟨hz,h⟩)

theorem polygonRayParity_eq_zero_of_im_lt {n : ℕ} (v : Fin n → ℂ) (z : ℂ)
    (h : ∀ i, z.im < (v i).im) : polygonRayParity v z = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [edgeRayParity,rayAbove,rayAbove,ite_eq_left (h i),ite_eq_left (h (finRotate n i)),
    zmod_two_add_self,zero_mul]

theorem polygonRayParity_eq_zero_of_im_ge {n : ℕ} (v : Fin n → ℂ) (z : ℂ)
    (h : ∀ i, (v i).im ≤ z.im) : polygonRayParity v z = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [edgeRayParity,rayAbove,rayAbove,ite_eq_right (not_lt.mpr (h i)),
    ite_eq_right (not_lt.mpr (h (finRotate n i))),add_zero,zero_mul]

theorem polygonRayParity_eq_zero_of_re_ge {n : ℕ} (v : Fin n → ℂ) (z : ℂ)
    (h : ∀ i, (v i).re ≤ z.re) : polygonRayParity v z = 0 := by
  exact Finset.sum_eq_zero (fun i _ => edgeRayParity_eq_zero_of_re_ge _ _ _ (h i) (h _))

theorem polygonRayParity_eq_zero_of_re_lt {n : ℕ} (v : Fin n → ℂ) (z : ℂ)
    (h : ∀ i, z.re < (v i).re) : polygonRayParity v z = 0 := by
  unfold polygonRayParity
  simp_rw [edgeRayParity_eq_height_of_re_lt _ _ _ (h _) (h _)]
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate n) (fun i => rayAbove (v i) z),
    zmod_two_add_self]

theorem polygonOddRegion_subset_rectangle {n : ℕ} (v : Fin n → ℂ) (R : ℝ)
    (hR : ∀ i, |(v i).re| ≤ R ∧ |(v i).im| ≤ R) :
    polygonOddRegion v ⊆ {z | |z.re| ≤ R ∧ |z.im| ≤ R} := by
  rintro z ⟨_,hodd⟩
  have hnonzero : polygonRayParity v z ≠ 0 := hodd ▸ one_ne_zero
  have hbounds (i : Fin n) : -R ≤ (v i).re ∧ (v i).re ≤ R ∧
      -R ≤ (v i).im ∧ (v i).im ≤ R :=
    ⟨(abs_le.mp (hR i).1).1,(abs_le.mp (hR i).1).2,
      (abs_le.mp (hR i).2).1,(abs_le.mp (hR i).2).2⟩
  constructor
  · apply abs_le.mpr
    constructor
    · by_contra hnot
      exact hnonzero (polygonRayParity_eq_zero_of_re_lt v z
        (fun i => (lt_of_not_ge hnot).trans_le (hbounds i).1))
    · by_contra hnot
      exact hnonzero (polygonRayParity_eq_zero_of_re_ge v z
        (fun i => (hbounds i).2.1.trans (le_of_not_ge hnot)))
  · apply abs_le.mpr
    constructor
    · by_contra hnot
      exact hnonzero (polygonRayParity_eq_zero_of_im_lt v z
        (fun i => (lt_of_not_ge hnot).trans_le (hbounds i).2.2.1))
    · by_contra hnot
      exact hnonzero (polygonRayParity_eq_zero_of_im_ge v z
        (fun i => (hbounds i).2.2.2.trans (le_of_not_ge hnot)))

theorem isBounded_polygonOddRegion {n : ℕ} (v : Fin n → ℂ) :
    Bornology.IsBounded (polygonOddRegion v) := by
  obtain ⟨R,hR⟩ := (Set.finite_range v).isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hv (i : Fin n) : ‖v i‖ ≤ R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hR (Set.mem_range_self i)
  have hbox := polygonOddRegion_subset_rectangle v R
    (fun i => ⟨(Complex.abs_re_le_norm _).trans (hv i),(Complex.abs_im_le_norm _).trans (hv i)⟩)
  apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R+R)).subset
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (hbox hz).1 (hbox hz).2)

end LinePackings
