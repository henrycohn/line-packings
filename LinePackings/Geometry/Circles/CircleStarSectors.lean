module

public import LinePackings.Geometry.Circles.CircleStarEdges
public import LinePackings.Geometry.Circles.CircleHullCyclicVertices
public import LinePackings.Geometry.Topology.CyclicOrderTools

/-! # Complete cyclic sectors of a finite unit-circle star

The same complete polygon family yields independent consecutive rays,
strict short angular gaps, a closed cone cover of the plane, and an exact
disjoint open-sector partition off every generator ray.
-/

public section

namespace LinePackings

private theorem cyclic_endpoint_pairs_ne {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hinj : Function.Injective v) {i j : Fin n} (hij : i ≠ j) :
    ({v i,v (finRotate n i)} : Set ℂ) ≠ {v j,v (finRotate n j)} := by
  intro heq
  have hi : v i ∈ ({v j,v (finRotate n j)} : Set ℂ) := heq ▸ Set.mem_insert (v i) _
  have hnext : v (finRotate n i) ∈ ({v j,v (finRotate n j)} : Set ℂ) :=
    heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases hi with hi | hi
  · exact hij (hinj hi)
  · have hi' : i = finRotate n j := hinj hi
    rcases hnext with hj | hj
    · have hj' : finRotate n i = j := hinj hj
      have htwice : finRotate n (finRotate n j) = j := by rw [← hi',hj']
      exact finRotate_twice_ne_self_of_three_le hn j htwice
    · exact hij ((finRotate n).injective (hinj hj))

theorem exists_circleStar_sector_partition {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) (hnorm : ∀ z ∈ K, ‖z‖ = 1)
    (hzero : (0 : ℂ) ∈ interior (convexHull ℝ K)) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → ℂ, Function.Injective v ∧ Set.range v = K ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ (convexHull ℝ K) (segment ℝ (v i) (v (finRotate n i))) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      frontier (convexHull ℝ K) = (⋃ i, segment ℝ (v i) (v (finRotate n i))) ∧
      (Set.univ : Set ℂ) = (⋃ i, (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set ℂ) : Set ℂ)) ∧
      (Pairwise fun i j => Disjoint (positivePairSector (v i) (v (finRotate n i)))
        (positivePairSector (v j) (v (finRotate n j)))) ∧
      (nonnegativeRayUnion K)ᶜ = (⋃ i, positivePairSector (v i) (v (finRotate n i))) := by
  obtain ⟨n,hn,v,hinj,hrange,hedge,hfront⟩ := exists_circleHull_cyclic_vertices hK hcard hnorm
  have hvmem (i : Fin n) : v i ∈ K := hrange ▸ Set.mem_range_self i
  have hgeometry (i : Fin n) : LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
      0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
      Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi := by
    obtain ⟨_,_,_,_,_,hli,_,_,hpos,hlt⟩ := exists_circleStar_edge_geometry hcard hnorm hzero
      (hvmem i) (hvmem (finRotate n i)) (hedge i).1 (hedge i).2
    exact ⟨hli,hpos,hlt⟩
  have hcover (x : ℂ) : ∃ i, x ∈ PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set ℂ) := by
    by_cases hx : x = 0
    · let i : Fin n := ⟨0,by omega⟩
      exact ⟨i,hx.symm ▸ (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set ℂ)).zero_mem⟩
    · have hz : NormedSpace.normalize x ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact NormedSpace.norm_normalize hx
      rw [← normalize_image_convexBody_frontier (hK.isCompact_convexHull ℝ) (convex_convexHull ℝ K) hzero] at hz
      obtain ⟨y,hy,hynx⟩ := hz
      rw [hfront] at hy
      obtain ⟨i,hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨a,b,ha,hb,_,heq⟩ := hy
      have hycone : y ∈ PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set ℂ) :=
        mem_coneHull_pair.mpr ⟨a,b,ha,hb,heq⟩
      have hnormy := (normalize_mem_pointedCone_iff _ y).mpr hycone
      rw [hynx] at hnormy
      exact ⟨i,(normalize_mem_pointedCone_iff _ x).mp hnormy⟩
  have hdis : Pairwise fun i j => Disjoint (positivePairSector (v i) (v (finRotate n i)))
      (positivePairSector (v j) (v (finRotate n j))) := by
    intro i j hij
    exact (positiveSector_disjoint_distinct_edge_cone hK hcard hnorm hzero
      (hvmem i) (hvmem (finRotate n i)) (hvmem j) (hvmem (finRotate n j))
      (hedge i).1 (hedge i).2 (hedge j).2 (cyclic_endpoint_pairs_ne hn v hinj hij)).mono_right
        (positivePairSector_subset_coneHull_pair _ _)
  have htrace (i : Fin n) : Disjoint (positivePairSector (v i) (v (finRotate n i))) (nonnegativeRayUnion K) :=
    positiveSector_disjoint_generator_rays hK hcard hnorm hzero
      (hvmem i) (hvmem (finRotate n i)) (hedge i).1 (hedge i).2
  refine ⟨n,hn,v,hinj,hrange,(fun i => ⟨(hedge i).1,(hedge i).2,hgeometry i⟩),hfront,?_,hdis,?_⟩
  · exact (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hcover x)).symm
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hxi⟩ := hcover x
      obtain ⟨a,b,ha,hb,heq⟩ := mem_coneHull_pair.mp hxi
      have ha' : 0 < a := lt_of_le_of_ne ha (by
        intro hzero
        apply hx
        exact ⟨v (finRotate n i),hvmem _,b,hb,by simpa only [← hzero,zero_smul,zero_add] using heq⟩)
      have hb' : 0 < b := lt_of_le_of_ne hb (by
        intro hzero
        apply hx
        exact ⟨v i,hvmem _,a,ha,by simpa only [← hzero,zero_smul,add_zero] using heq⟩)
      exact Set.mem_iUnion.mpr ⟨i,a,b,ha',hb',heq⟩
    · intro hx hxray
      obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (htrace i) hxi hxray

end LinePackings
