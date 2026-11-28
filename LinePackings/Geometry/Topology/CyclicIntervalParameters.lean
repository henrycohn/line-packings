module

public import LinePackings.Geometry.Circles.ClosedCircleIntervals
public import LinePackings.Geometry.Topology.CyclicOrderTools
import LinePackings.Geometry.ClosedSequenceCycles
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # All closed edge intervals on the standard additive circle

The i-th interval has literal coordinate i+t modulo n. Its complete equality
kernel consists only of identical coordinates and the two oriented cyclic
endpoint seams. Every circle point has a representative in these intervals.
-/

public section

namespace LinePackings

/-- The full i-th closed edge interval, in the real circle of period n. -/
@[expose] noncomputable def cyclicIntervalPoint {n : ℕ} (i : Fin n) (t : unitInterval) :
    AddCircle (n : ℝ) := (((i.val : ℝ) + (t : ℝ) : ℝ) : AddCircle (n : ℝ))

theorem cyclicIntervalPoint_zero {n : ℕ} (i : Fin n) :
    cyclicIntervalPoint i 0 = ((i.val : ℝ) : AddCircle (n : ℝ)) := by
  change (((i.val : ℝ)+0 : ℝ) : AddCircle (n : ℝ)) = _
  rw [add_zero]

theorem continuous_cyclicIntervalPoint {n : ℕ} (i : Fin n) :
    Continuous (cyclicIntervalPoint i) :=
  (AddCircle.continuous_mk' (n : ℝ)).comp (continuous_const.add continuous_subtype_val)

theorem cyclicIntervalPoint_seam {n : ℕ} (i : Fin n) :
    cyclicIntervalPoint i 1 = cyclicIntervalPoint (finRotate n i) 0 := by
  rw [cyclicIntervalPoint_zero]
  change (((i.val : ℝ)+1 : ℝ) : AddCircle (n : ℝ)) = _
  by_cases hi : i.val+1 = n
  · have hrot : (finRotate n i).val = 0 := by rw [finRotate_val_eq_mod,hi,Nat.mod_self]
    have heq : (i.val : ℝ)+1 = (n : ℝ) := by exact_mod_cast hi
    rw [heq,hrot,Nat.cast_zero]
    exact AddCircle.coe_period (n : ℝ)
  · have hlt : i.val+1 < n := by omega
    have hrot : (finRotate n i).val = i.val+1 := by
      rw [finRotate_val_eq_mod,Nat.mod_eq_of_lt hlt]
    rw [hrot,Nat.cast_add,Nat.cast_one]

theorem cyclicIntervalPoint_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun p : Σ _ : Fin n, unitInterval => cyclicIntervalPoint p.1 p.2) := by
  let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  intro x
  let y := AddCircle.equivIco (n : ℝ) 0 x
  have hy0 : 0 ≤ y.val := y.property.1
  have hyn : y.val < (n : ℝ) := by simpa only [zero_add] using y.property.2
  let i : Fin n := ⟨⌊y.val⌋₊,(Nat.floor_lt hy0).mpr hyn⟩
  let t : unitInterval := ⟨y.val-(i.val : ℝ),by
    refine ⟨sub_nonneg.mpr (Nat.floor_le hy0),?_⟩
    have h := Nat.lt_floor_add_one y.val
    change y.val-(⌊y.val⌋₊ : ℝ) ≤ 1
    linarith only [h]⟩
  refine ⟨⟨i,t⟩,?_⟩
  change ((((i.val : ℝ)+(y.val-(i.val : ℝ))) : ℝ) : AddCircle (n : ℝ)) = x
  have heq : (i.val : ℝ)+(y.val-(i.val : ℝ)) = y.val := by linarith
  rw [heq]
  exact AddCircle.coe_equivIco

theorem cyclicIntervalPoint_eq_iff {n : ℕ} (i j : Fin n) (s t : unitInterval) :
    cyclicIntervalPoint i s = cyclicIntervalPoint j t ↔
      (i = j ∧ s = t) ∨ (s = 1 ∧ t = 0 ∧ finRotate n i = j) ∨
        (s = 0 ∧ t = 1 ∧ i = finRotate n j) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hbound (a : Fin n) (u : unitInterval) : (a.val : ℝ)+(u : ℝ) ∈ Set.Icc 0 (n : ℝ) := by
    have han : (a.val : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt a.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) u.property.1,by linarith only [han,u.property.2]⟩
  have hrot (a b : Fin n) (h : a.val+1 = b.val) : finRotate n a = b := by
    apply Fin.ext
    rw [finRotate_val_eq_mod,h,Nat.mod_eq_of_lt b.isLt]
  have hwrap (a b : Fin n) (u v : unitInterval)
      (ha : (a.val : ℝ)+(u : ℝ) = (n : ℝ)) (hb : (b.val : ℝ)+(v : ℝ) = 0) :
      u = 1 ∧ v = 0 ∧ finRotate n a = b := by
    have hbr : (b.val : ℝ) = 0 := by
      linarith only [hb,(Nat.cast_nonneg b.val : (0 : ℝ) ≤ (b.val : ℝ)),v.property.1]
    have hb0 : b.val = 0 := by exact_mod_cast hbr
    have hv0 : v = 0 := Subtype.ext (by change (v : ℝ) = 0; linarith only [hb,hbr])
    have hna : n ≤ a.val+1 := by
      have h : (n : ℝ) ≤ (a.val : ℝ)+1 := by linarith only [ha,u.property.2]
      exact_mod_cast h
    have han : a.val+1 = n := by omega
    have har : (a.val : ℝ)+1 = (n : ℝ) := by exact_mod_cast han
    have hu1 : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith only [ha,har])
    refine ⟨hu1,hv0,Fin.ext ?_⟩
    rw [finRotate_val_eq_mod,han,Nat.mod_self,hb0]
  constructor
  · intro h
    have heq := (addCircle_eq_iff_of_mem_Icc (by exact_mod_cast hn) (hbound i s) (hbound j t)).mp h
    rcases heq with h | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rcases (nat_add_unitInterval_eq_iff i.val j.val s t).mp h with
        ⟨hij,hst⟩ | ⟨hij,hs,ht⟩ | ⟨hji,hs,ht⟩
      · exact Or.inl ⟨Fin.ext hij,hst⟩
      · exact Or.inr (Or.inl ⟨hs,ht,hrot i j hij⟩)
      · exact Or.inr (Or.inr ⟨hs,ht,(hrot j i hji).symm⟩)
    · exact Or.inr (Or.inl (hwrap i j s t hi hj))
    · obtain ⟨ht,hs,hji⟩ := hwrap j i t s hj hi
      exact Or.inr (Or.inr ⟨hs,ht,hji.symm⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · exact cyclicIntervalPoint_seam i
    · exact (cyclicIntervalPoint_seam j).symm

end LinePackings
