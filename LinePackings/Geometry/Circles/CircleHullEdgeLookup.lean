module

public import LinePackings.Geometry.Circles.CircleHullCyclicVertices

/-! # Keeping complete exposed-edge lookup with the same cyclic family

The stronger graph producer supplies every edge occurrence. This theorem
retains that information together with the whole frontier equality for
one common complex-valued family.
-/

public section

namespace LinePackings

theorem exists_circleHull_cyclic_vertices_with_lookup {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → ℂ, Function.Injective v ∧ Set.range v = K ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ (convexHull ℝ K) (segment ℝ (v i) (v (finRotate n i)))) ∧
      (∀ p ∈ K, ∀ q ∈ K, (p ≠ q ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p q)) ↔
        ∃ i, (v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p)) ∧
      frontier (convexHull ℝ K) = ⋃ i, segment ℝ (v i) (v (finRotate n i)) := by
  obtain ⟨n,hn,w,hw,hstep,hedges⟩ := exists_exposedChordGraph_cyclic_vertices hK hcard hnorm
  let v : Fin n → ℂ := fun i => (w i).val
  have hinj : Function.Injective v := fun i j h => hw.1 (Subtype.ext h)
  have hrange : Set.range v = K := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (w i).property
    · intro hz
      obtain ⟨i,hi⟩ := hw.2 ⟨z,hz⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨n,hn,v,hinj,hrange,?_,?_,?_⟩
  · intro i
    exact ⟨fun h => (hstep i).1 (Subtype.ext h),(hstep i).2⟩
  · intro p hp q hq
    have h := hedges ⟨p,hp⟩ ⟨q,hq⟩
    change ((⟨p,hp⟩ : K) ≠ ⟨q,hq⟩ ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p q)) ↔
      ∃ i, (w i = ⟨p,hp⟩ ∧ w (finRotate n i) = ⟨q,hq⟩) ∨
        (w i = ⟨q,hq⟩ ∧ w (finRotate n i) = ⟨p,hp⟩) at h
    simpa only [ne_eq,Subtype.ext_iff] using h
  · rw [← exposedChordTrace_eq_frontier hK hcard hnorm]
    ext x
    constructor
    · rintro ⟨a,b,hab,hx⟩
      obtain ⟨i,h | h⟩ := (hedges a b).mp hab
      · apply Set.mem_iUnion.mpr
        refine ⟨i,?_⟩
        change x ∈ segment ℝ (w i).val (w (finRotate n i)).val
        rwa [h.1,h.2]
      · apply Set.mem_iUnion.mpr
        refine ⟨i,?_⟩
        change x ∈ segment ℝ (w i).val (w (finRotate n i)).val
        rw [h.1,h.2,segment_symm]
        exact hx
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨w i,w (finRotate n i),hstep i,hi⟩


end LinePackings
