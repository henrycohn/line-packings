module

public import LinePackings.Geometry.Topology.TriangleCornerBarriers
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Closed triangles and strict corner segments

The affine height and full triangle inequalities retain all boundary marks.
Linear functionals control endpoints of an entire intersecting segment.
-/

public section

namespace LinePackings

theorem linearMap_endpoint_le_of_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {u v z : E} (hz : z ∈ segment ℝ u v) :
    f u ≤ f z ∨ f v ≤ f z := by
  have hmap := ((mem_segment_iff_wbtw.mp hz).map f.toAffineMap).mem_segment
  exact min_le_iff.mp ((segment_subset_uIcc (𝕜 := ℝ) (f u) (f v) hmap).1)

theorem linearMap_right_eq_of_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) {u v z : E} (hz : z ∈ openSegment ℝ u v)
    (heq : f z = f u) : f v = f u := by
  obtain ⟨a,b,_,hb,hab,hz⟩ := hz
  have h := congrArg f hz
  rw [map_add,map_smul,map_smul,heq] at h
  change a*f u+b*f v = f u at h
  have hmul : b*(f v-f u) = 0 := by
    calc
      b*(f v-f u) = (a*f u+b*f v)-(a+b)*f u := by ring
      _ = 0 := by rw [h,hab,one_mul,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb.ne')

theorem convex_corner_triangle :
    Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} :=
  ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
    (((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
      ((convex_Iic (1 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ+LinearMap.snd ℝ ℝ ℝ)))

theorem mem_corner_base_iff (z : ℝ × ℝ) :
    z ∈ segment ℝ (1,0) (0,1) ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 = 1 := by
  constructor
  · rintro ⟨a,b,ha,hb,hab,heq⟩
    have hx : a = z.1 := by simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,mul_one,add_zero] using congrArg Prod.fst heq
    have hy : b = z.2 := by simpa only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,zero_add] using congrArg Prod.snd heq
    exact ⟨hx ▸ ha,hy ▸ hb,hx ▸ hy ▸ hab⟩
  · rintro ⟨hx,hy,hs⟩
    refine ⟨z.1,z.2,hx,hy,hs,?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]

theorem corner_base_openSegment_positive {z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ (1,0) (0,1)) :
    0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 = 1 := by
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hz
  have hx : a = z.1 := by simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,mul_one,add_zero] using congrArg Prod.fst heq
  have hy : b = z.2 := by simpa only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_zero,mul_one,zero_add] using congrArg Prod.snd heq
  exact ⟨hx ▸ ha,hy ▸ hb,hx ▸ hy ▸ hab⟩

theorem corner_radial_openSegment_positive {w z : ℝ × ℝ}
    (hwx : 0 < w.1) (hwy : 0 < w.2) (hz : z ∈ openSegment ℝ (0,0) w) :
    0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < w.1+w.2 := by
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hz
  have hx : b*w.1 = z.1 := by simpa only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,zero_add] using congrArg Prod.fst heq
  have hy : b*w.2 = z.2 := by simpa only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_zero,zero_add] using congrArg Prod.snd heq
  refine ⟨hx ▸ mul_pos hb hwx,hy ▸ mul_pos hb hwy,?_⟩
  rw [← hx,← hy,← mul_add]
  have hb1 : b < 1 := by linarith only [ha,hab]
  exact (mul_lt_mul_of_pos_right hb1 (add_pos hwx hwy)).trans_eq (one_mul _)

theorem corner_triangle_eq_convexHull :
    {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} =
      convexHull ℝ {(1,0),(0,0),(0,1)} := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨hx,hy,hs⟩ := hz
    let w : Fin 3 → ℝ := ![z.1,1-z.1-z.2,z.2]
    let p : Fin 3 → ℝ × ℝ := ![(1,0),(0,0),(0,1)]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact hx
      · change 0 ≤ 1-z.1-z.2
        linarith only [hs]
      · exact hy
    have hsum : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_three]
      change z.1+(1-z.1-z.2)+z.2 = 1
      ring
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ convexHull ℝ {(1,0),(0,0),(0,1)} := by
      intro i _
      apply subset_convexHull
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hm := (convex_convexHull ℝ ({(1,0),(0,0),(0,1)} : Set (ℝ × ℝ))).sum_mem hw hsum hp
    have heq : (∑ i, w i • p i) = z := by
      rw [Fin.sum_univ_three]
      change z.1 • ((1 : ℝ),0)+(1-z.1-z.2) • (0,0)+z.2 • (0,1) = z
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
    exact heq ▸ hm
  · apply convexHull_min
    · rintro z (rfl | rfl | rfl) <;> norm_num
    · exact convex_corner_triangle


end LinePackings
