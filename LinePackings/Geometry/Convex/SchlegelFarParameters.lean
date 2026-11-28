module

public import LinePackings.Geometry.Convex.SchlegelProjection
public import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-! # A continuous, strictly positive far-ray maximum on the entire facet

The opposite support supplies one uniform positive lower bound, including
all boundary points. The finite maximum includes every other support and
is attained. Thus its reciprocal never needs an exceptional branch.
-/

public section

namespace LinePackings

theorem exists_schlegel_far_parameters {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (a : I → E →L[ℝ] ℝ) (i₀ : I) (v : E) (hv : 1 < a i₀ v)
    (hother : ∀ i, i ≠ i₀ → a i v < 1)
    (j : I) (hj : j ≠ i₀) (hopp : a j = -a i₀) :
    ∃ m : {y : E // (∀ i, a i y ≤ 1) ∧ a i₀ y = 1} → ℝ,
      Continuous m ∧ ∀ y,
        (a i₀ v-1)/(a i₀ v+1) ≤ m y ∧ 0 < m y ∧ m y ≤ 1 ∧
        (∀ i, i ≠ i₀ → a i (y.val-v)/(1-a i v) ≤ m y) ∧
        ∃ i, i ≠ i₀ ∧ a i (y.val-v)/(1-a i v) = m y := by
  classical
  let t := Finset.univ.erase i₀
  have ht : t.Nonempty := ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
  let m (y : {y : E // (∀ i, a i y ≤ 1) ∧ a i₀ y = 1}) :=
    t.sup' ht (fun i => a i (y.val-v)/(1-a i v))
  have hcont : Continuous m := by
    apply Continuous.finset_sup'_apply ht
    intro i _
    exact ((a i).continuous.comp (continuous_subtype_val.sub continuous_const)).div_const _
  refine ⟨m,hcont,?_⟩
  intro y
  have hbound (i : I) (hi : i ≠ i₀) : a i (y.val-v)/(1-a i v) ≤ m y :=
    Finset.le_sup' (f := fun i => a i (y.val-v)/(1-a i v))
      (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
  have hjval : a j (y.val-v)/(1-a j v) = (a i₀ v-1)/(a i₀ v+1) := by
    rw [hopp,neg_apply,neg_apply,map_sub,y.property.2]
    congr 1 <;> ring
  have hlower : (a i₀ v-1)/(a i₀ v+1) ≤ m y := by
    rw [← hjval]
    exact hbound j hj
  have hpos : 0 < m y := lt_of_lt_of_le
    (div_pos (sub_pos.mpr hv) (add_pos (lt_trans zero_lt_one hv) zero_lt_one)) hlower
  have hle : m y ≤ 1 := by
    apply (Finset.sup'_le_iff (f := fun i => a i (y.val-v)/(1-a i v)) ht).mpr
    intro i hi
    apply (div_le_one (sub_pos.mpr (hother i (Finset.mem_erase.mp hi).1))).mpr
    rw [map_sub]
    exact sub_le_sub_right (y.property.1 i) _
  obtain ⟨i,hi,hmax⟩ := Finset.exists_mem_eq_sup' ht (fun i => a i (y.val-v)/(1-a i v))
  exact ⟨hlower,hpos,hle,hbound,i,(Finset.mem_erase.mp hi).1,hmax.symm⟩

end LinePackings
