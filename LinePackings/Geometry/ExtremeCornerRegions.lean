module

public import LinePackings.Geometry.Convex.ExteriorHalfspaces
public import LinePackings.Geometry.Convex.PlanarLocalSectors
public import LinePackings.Geometry.TwoLocalSides
public import LinePackings.Geometry.Convex.AffineCornerCoordinates
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Lemmas

/-! # The positive local side at the actual extreme corner is bounded

The strict supporting half-plane is proved exterior by unboundedness.
A low supporting strip excludes every nonincident edge. In the original
corner chart, a negative diagonal point then labels the reflex local side
as exterior, so the positive quadrant is the actual bounded side.
-/

public section

namespace LinePackings

theorem exists_extreme_corner_region_square {n : ℕ} (hn : 3 ≤ n)
    (c : AddCircle (n : ℝ) → ℂ)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (U V : Set ℂ) (hoU : IsOpen U) (hoV : IsOpen V) (hd : Disjoint U V)
    (hcover : U ∪ V = (Set.range c)ᶜ) (hfU : frontier U = Set.range c) (hfV : frontier V = Set.range c)
    (hbounded : Bornology.IsBounded U)
    (hcomponent : ∀ x ∈ U, connectedComponentIn (Set.range c)ᶜ x = U)
    (f : ℂ →ₗ[ℝ] ℝ) (i : Fin n)
    (hmin : ∀ j, j ≠ i → f (cyclicPolygon c i) < f (cyclicPolygon c j))
    (A : ℂ ≃ᵃ[ℝ] ℝ × ℝ) (hAo : A (cyclicPolygon c i) = (0,0))
    (hAa : A (cyclicPolygon c ((finRotate n).symm i)) = (1,0))
    (hAb : A (cyclicPolygon c (finRotate n i)) = (0,1)) :
    {z : ℂ | f z < f (cyclicPolygon c i)} ⊆ V ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        U ∩ A ⁻¹' planeSquare r = A ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}) ∧
        V ∩ A ⁻¹' planeSquare r = A ⁻¹' (planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0}) := by
  let v := cyclicPolygon c
  let p := (finRotate n).symm i
  let q := finRotate n i
  have hpi : p ≠ i := by
    intro h
    have heq := congrArg (finRotate n) h
    rw [(finRotate n).apply_symm_apply] at heq
    exact finRotate_ne_self_of_two_le (by omega) i heq.symm
  have hqi : q ≠ i := finRotate_ne_self_of_two_le (by omega) i
  have hrotp : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hminall (j : Fin n) : f (v i) ≤ f (v j) := by
    by_cases hji : j = i
    · rw [hji]
    · exact (hmin j hji).le
  have hlower := cyclicPolygon_linearMap_lower_bound (by omega : 0 < n) c hseg f (f (v i)) hminall
  have hw : 0 < f (v q-v i) := by rw [map_sub]; exact sub_pos.mpr (hmin q hqi)
  have hnegative : {z : ℂ | f z < f (v i)} ⊆ V := by
    apply preconnected_unbounded_subset_exterior hcover hbounded hcomponent
      ((convex_Iio (f (v i))).linear_preimage f).isPreconnected
    · intro z hz hzC
      exact not_lt_of_ge (hlower z hzC) hz
    · exact not_isBounded_linearMap_preimage_Iio f (v q-v i) hw (f (v i))
  refine ⟨hnegative,?_⟩
  obtain ⟨j,hji,hjmin⟩ := Set.exists_min_image {j : Fin n | j ≠ i}
    (fun j => f (v j)) (Set.toFinite _) ⟨q,hqi⟩
  let b := f (v j)
  have hib : f (v i) < b := hmin j hji
  have hother (l : Fin n) (hli : l ≠ i) : b ≤ f (v l) := hjmin l hli
  let H : ℂ ≃ₜ ℝ × ℝ :=
    { A.toEquiv with
      continuous_toFun := (AffineMap.continuous_linear_iff (f := A.toAffineMap)).mp
        A.linear.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := by
        change Continuous (A.symm : ℝ × ℝ → ℂ)
        exact (AffineMap.continuous_linear_iff (f := A.symm.toAffineMap)).mp
          A.symm.linear.toLinearMap.continuous_of_finiteDimensional }
  let N : Set ℂ := {z | f z < b}
  have hN : IsOpen N := isOpen_lt f.continuous_of_finiteDimensional continuous_const
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp (H.isOpenMap N hN) 0 ⟨v i,hib,hAo⟩
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  let W := H ⁻¹' planeSquare r
  let S := H ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2})
  let T := H ⁻¹' (planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0})
  have hW : IsOpen W := (isOpen_planeSquare r).preimage H.continuous
  have hiW : v i ∈ W := by change A (v i) ∈ planeSquare r; rw [hAo]; exact zero_mem_planeSquare hr
  have hWsub : W ⊆ N := by
    intro x hx
    have hxB : H x ∈ Metric.ball 0 ε := Metric.ball_subset_ball (min_le_left ε 1)
      (planeSquare_eq_ball r ▸ hx)
    obtain ⟨y,hy,hyx⟩ := hεsub hxB
    exact H.injective hyx ▸ hy
  let C := segment ℝ (v i) (v p) ∪ segment ℝ (v i) (v q)
  have hboundary : Set.range c = ⋃ l, segment ℝ (v l) (v (finRotate n l)) := by
    rw [← cyclicPolygon_boundary (by omega : 0 < n) c hseg]
    change (⋃ l, (cyclicPolygon c).edgeSet ℝ l) = _
    simp_rw [cyclicPolygon_edgeSet]
    rfl
  have htrace (x : ℂ) (hxW : x ∈ W) : x ∈ Set.range c ↔ x ∈ C := by
    rw [hboundary]
    constructor
    · intro hx
      obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
      by_cases hli : l = i
      · subst l; exact Or.inr hl
      by_cases hlp : l = p
      · subst l; left; rw [hrotp,segment_symm] at hl; exact hl
      have hhead : finRotate n l ≠ i := fun h => hlp ((finRotate n).injective (h.trans hrotp.symm))
      have hge : b ≤ f x := ((convex_Ici b).linear_preimage f).segment_subset
        (hother l hli) (hother _ hhead) hl
      exact False.elim (not_lt_of_ge hge (hWsub hxW))
    · rintro (hx | hx)
      · refine Set.mem_iUnion.mpr ⟨p,?_⟩; rw [hrotp,segment_symm]; exact hx
      · exact Set.mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨hSopen,hTopen,hSp,hTp,hdis,hstd⟩ := planeSquare_corner_sides hr hr1
  have hpre (D : Set (ℝ × ℝ)) : H ⁻¹' D = H.symm '' D := by
    rw [H.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
  have hSconn : IsPreconnected S := by
    rw [show S = H ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}) from rfl,hpre]
    exact (hSp.image' H.symm.continuous.continuousOn).isConnected.isPreconnected
  have hTconn : IsPreconnected T := by
    rw [show T = H ⁻¹' (planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0}) from rfl,hpre]
    exact (hTp.image' H.symm.continuous.continuousOn).isConnected.isPreconnected
  have hmodel : H '' C = segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1) := by
    change A.toAffineMap '' _ = _
    rw [Set.image_union,image_segment,image_segment]
    change segment ℝ (A (v i)) (A (v p)) ∪ segment ℝ (A (v i)) (A (v q)) = _
    rw [hAo,hAa,hAb]
  have hlocal : W \ Set.range c = S ∪ T := by
    have hdiff : W \ Set.range c = W \ C := by
      ext x
      constructor
      · rintro ⟨hx,hn⟩; exact ⟨hx,fun h => hn ((htrace x hx).mpr h)⟩
      · rintro ⟨hx,hn⟩; exact ⟨hx,fun h => hn ((htrace x hx).mp h)⟩
    rw [hdiff]
    have hC : H ⁻¹' (H '' C) = C := Set.preimage_image_eq C H.injective
    change H ⁻¹' planeSquare r \ C = _
    rw [← hC,← Set.preimage_sdiff,hmodel,hstd,Set.preimage_union]
  let d := (v p-v i)+(v q-v i)
  let z := (-r/2) • d+v i
  have hLa : A.linear (v p-v i) = (1,0) := by
    have h := A.toAffineMap.linear_apply_vsub (v p) (v i)
    change A.linear (v p-v i) = A (v p)-A (v i) at h
    rwa [hAa,hAo,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero] at h
  have hLb : A.linear (v q-v i) = (0,1) := by
    have h := A.toAffineMap.linear_apply_vsub (v q) (v i)
    change A.linear (v q-v i) = A (v q)-A (v i) at h
    rwa [hAb,hAo,show ((0,0) : ℝ × ℝ) = 0 from rfl,sub_zero] at h
  have hAz : A z = (-r/2,-r/2) := by
    have hz := A.map_vadd (v i) ((-r/2) • d)
    change A z = A.linear ((-r/2) • d)+A (v i) at hz
    have hlin : A.linear d = (1,1) := by
      change A.linear ((v p-v i)+(v q-v i)) = _
      rw [map_add A.linear,hLa,hLb]
      ext <;> simp only [Prod.fst_add,Prod.snd_add,zero_add,add_zero]
    have hsmul : A.linear ((-r/2) • d) = (-r/2) • ((1,1) : ℝ × ℝ) :=
      (map_smul A.linear (-r/2) d).trans (congrArg (fun x : ℝ × ℝ => (-r/2) • x) hlin)
    rw [hsmul,hAo] at hz
    exact hz.trans (by apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,mul_one,add_zero])
  have hzT : z ∈ T := by
    change A z ∈ planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0}
    rw [hAz]
    refine ⟨?_,Or.inl (by change -r/2 < 0; linarith only [hr])⟩
    change (-r < -r/2 ∧ -r/2 < r) ∧ (-r < -r/2 ∧ -r/2 < r)
    constructor <;> constructor <;> linarith only [hr]
  have hfd : 0 < f d := by
    change 0 < f ((v p-v i)+(v q-v i))
    rw [map_add,map_sub,map_sub]
    linarith only [hmin p hpi,hmin q hqi]
  have hfz : f z < f (v i) := by
    change f ((-r/2) • d+v i) < f (v i)
    rw [map_add,map_smul]
    change (-r/2)*f d+f (v i) < f (v i)
    have hneg : -r/2 < 0 := by linarith only [hr]
    have hprod : (-r/2)*f d < 0 := mul_neg_of_neg_of_pos hneg hfd
    linarith only [hprod]
  have hzV : z ∈ V := hnegative hfz
  have hiC : v i ∈ Set.range c := ⟨cyclicIntervalPoint i 0,rfl⟩
  have hcases := local_sides_eq_of_two_preconnected_pieces hoU hoV hd hcover hW hiW
    (frontier_subset_closure (hfU.symm ▸ hiC)) (frontier_subset_closure (hfV.symm ▸ hiC))
    hSconn hTconn hlocal
  refine ⟨r,hr,hr1,?_⟩
  rcases hcases with hgood | hbad
  · exact hgood
  · have hzU : z ∈ U := ((hbad.1.symm ▸ hzT) : z ∈ U ∩ W).1
    exact False.elim (Set.disjoint_left.mp hd hzU hzV)

end LinePackings
