module

public import LinePackings.Geometry.Convex.ExposedChordCycles
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # A complete cyclic vertex family for every finite planar circle hull

The finite rotation gives the closing edge as well as the ordinary next
edges. Cycle simplicity gives injectivity; the all-edge theorem gives the
whole frontier equality, not merely a spanning list of generators.
-/

public section

namespace LinePackings

private theorem val_finRotate_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with hi
    · subst i
      simp only [Fin.val_last,Nat.mod_self]
    · have hlt := Fin.val_lt_last hi
      exact (Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)).symm

private theorem getVert_finRotate {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (i : Fin p.length) :
    p.getVert (finRotate p.length i).val = p.getVert (i.val+1) := by
  rw [val_finRotate_mod]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.is_lt) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · change i.val+1 = p.length at h
    rw [h,Nat.mod_self]
    simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]

theorem exists_exposedChordGraph_cyclic_vertices {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n → K, Function.Bijective w ∧
      (∀ i, (exposedChordGraph K).Adj (w i) (w (finRotate n i))) ∧
      ∀ a b : K, (exposedChordGraph K).Adj a b ↔
        ∃ i, (w i = a ∧ w (finRotate n i) = b) ∨ (w i = b ∧ w (finRotate n i) = a) := by
  obtain ⟨u,p,hp,hverts,hedges⟩ := exists_exposedChordGraph_cycle hK hcard hnorm
  let w : Fin p.length → K := fun i => p.getVert i.val
  have hlength := hp.three_le_length
  have hinj : Function.Injective w := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by have := i.is_lt; change i.val ≤ p.length-1; omega)
      (by have := j.is_lt; change j.val ≤ p.length-1; omega) hij
  have hsurj : Function.Surjective w := by
    intro a
    have ha : a ∈ p.toSubgraph.verts := hverts.symm ▸ Set.mem_univ a
    obtain ⟨i,hi,hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
      ((p.mem_verts_toSubgraph).mp ha)
    by_cases heq : i = p.length
    · refine ⟨⟨0,by omega⟩,?_⟩
      change p.getVert 0 = a
      rw [← hi,heq]
      simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]
    · exact ⟨⟨i,lt_of_le_of_ne hle heq⟩,hi⟩
  have hstep (i : Fin p.length) : (exposedChordGraph K).Adj (w i) (w (finRotate p.length i)) := by
    change (exposedChordGraph K).Adj (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [getVert_finRotate]
    exact p.adj_getVert_succ i.is_lt
  refine ⟨p.length,hlength,w,⟨hinj,hsurj⟩,hstep,?_⟩
  intro a b
  constructor
  · intro hab
    obtain ⟨i,hi,hilt⟩ := p.toSubgraph_adj_iff.mp ((hedges a b).mpr hab)
    have hpair : (p.getVert i = a ∧ p.getVert (i+1) = b) ∨
        (p.getVert i = b ∧ p.getVert (i+1) = a) := by
      simpa only [Sym2.eq,Sym2.rel_iff] using hi
    refine ⟨⟨i,hilt⟩,?_⟩
    change (p.getVert i = a ∧ p.getVert (finRotate p.length ⟨i,hilt⟩).val = b) ∨
      (p.getVert i = b ∧ p.getVert (finRotate p.length ⟨i,hilt⟩).val = a)
    rwa [getVert_finRotate]
  · rintro ⟨i,h | h⟩
    · exact h.1 ▸ h.2 ▸ hstep i
    · exact h.2 ▸ h.1 ▸ (hstep i).symm

theorem exists_circleHull_cyclic_vertices {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → ℂ, Function.Injective v ∧ Set.range v = K ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ (convexHull ℝ K) (segment ℝ (v i) (v (finRotate n i)))) ∧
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
  refine ⟨n,hn,v,hinj,hrange,?_,?_⟩
  · intro i
    exact ⟨fun h => (hstep i).1 (Subtype.ext h),(hstep i).2⟩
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
