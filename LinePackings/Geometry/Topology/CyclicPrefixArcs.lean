module

public import LinePackings.Geometry.Topology.ArcIntervalParameters
public import LinePackings.Geometry.Topology.CyclicIntervalTranslations
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Separation.Hausdorff

/-! # Complete embedded finite prefixes of the same supplied marked circle

The source is the independent standard unit interval. Every original edge
parameter and internal join is retained on its exact subdivision piece.
The distinct arc ends are not identified when the prefix is shorter than
the whole positive period.
-/

public section

namespace LinePackings

/-- The literal length-m prefix of c starting at the original marked point j. -/
@[expose] noncomputable def cyclicPrefixArc {E : Type*} {n : ℕ}
    (c : AddCircle (n : ℝ) → E) (m : ℕ) (j : Fin n) (t : unitInterval) : E :=
  c ((((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)

theorem cyclicPrefixArc_apply {E : Type*} {n : ℕ}
    (c : AddCircle (n : ℝ) → E) (m : ℕ) (j : Fin n) (t : unitInterval) :
    cyclicPrefixArc c m j t =
      c ((((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := rfl

theorem cyclicPrefixArc_zero {E : Type*} {n : ℕ}
    (c : AddCircle (n : ℝ) → E) (m : ℕ) (j : Fin n) :
    cyclicPrefixArc c m j 0 = c (cyclicIntervalPoint j 0) := by
  rw [cyclicPrefixArc_apply]
  change c ((((m : ℝ)*0 : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) = _
  rw [mul_zero,AddCircle.coe_zero,zero_add]

theorem cyclicPrefixArc_one {E : Type*} {n : ℕ}
    (c : AddCircle (n : ℝ) → E) (m : ℕ) (j : Fin n) :
    cyclicPrefixArc c m j 1 = c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by
  rw [cyclicPrefixArc_apply]
  change c ((((m : ℝ)*1 : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) = _
  rw [mul_one]

theorem continuous_cyclicPrefixArc {E : Type*} [TopologicalSpace E] {n : ℕ}
    (c : AddCircle (n : ℝ) → E) (hc : Continuous c) (m : ℕ) (j : Fin n) :
    Continuous (cyclicPrefixArc c m j) :=
  hc.comp (((AddCircle.continuous_mk' (n : ℝ)).comp
    (continuous_const.mul continuous_subtype_val)).add continuous_const)

theorem isClosedEmbedding_cyclicPrefixArc {E : Type*} [TopologicalSpace E] [T2Space E]
    {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (c : AddCircle (n : ℝ) → E) (hc : Topology.IsClosedEmbedding c) (j : Fin n) :
    Topology.IsClosedEmbedding (cyclicPrefixArc c m j) := by
  let : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (hm.trans hmn)⟩
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  apply (continuous_cyclicPrefixArc c hc.continuous m j).isClosedEmbedding
  intro s t hst
  have harg : (((m : ℝ)*(s : ℝ) : ℝ) : AddCircle (n : ℝ)) =
      (((m : ℝ)*(t : ℝ) : ℝ) : AddCircle (n : ℝ)) := add_right_cancel (hc.injective hst)
  have hbound (u : unitInterval) : (m : ℝ)*(u : ℝ) ∈ Set.Ico 0 ((0 : ℝ)+(n : ℝ)) := by
    refine ⟨mul_nonneg hmR.le u.property.1,?_⟩
    rw [zero_add]
    have hmu : (m : ℝ)*(u : ℝ) ≤ (m : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 hmR.le
    exact hmu.trans_lt hmnR
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (n : ℝ)) (a := 0) (hbound s) (hbound t)).mp harg
  exact Subtype.ext ((mul_right_inj' hmR.ne').mp hreal)

theorem range_cyclicPrefixArc {E : Type*} {n m : ℕ} (hm : 0 < m)
    (c : AddCircle (n : ℝ) → E) (j : Fin n) :
    Set.range (cyclicPrefixArc c m j) =
      (fun x : ℝ => c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) '' Set.Icc 0 (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨(m : ℝ)*(t : ℝ),⟨mul_nonneg hmR.le t.property.1,?_⟩,rfl⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 hmR.le
  · rintro ⟨x,hx,rfl⟩
    let t : unitInterval := ⟨x/(m : ℝ),⟨div_nonneg hx.1 hmR.le,(div_le_one hmR).mpr hx.2⟩⟩
    refine ⟨t,?_⟩
    rw [cyclicPrefixArc_apply]
    change c (((((m : ℝ)*(x/(m : ℝ)) : ℝ)) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) = _
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hmR.ne']

theorem cyclicPrefixArc_piece {E : Type*} {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (c : AddCircle (n : ℝ) → E) (j : Fin n) (i : Fin m) (t : unitInterval) :
    cyclicPrefixArc c m j (arcIntervalPoint hm i t) =
      c (cyclicIntervalPoint (finCycle j ⟨i.val,i.isLt.trans hmn⟩) t) := by
  rw [cyclicPrefixArc_apply,arcIntervalPoint_val,← mul_div_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)),cyclicIntervalPoint_zero]
  exact (congrArg c (cyclicIntervalPoint_finCycle j ⟨i.val,i.isLt.trans hmn⟩ t)).symm

theorem cyclicPrefixArc_piece_straight {n m : ℕ} (hm : 0 < m) (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (j : Fin n) (i : Fin m) :
    Set.range (fun t : unitInterval => cyclicPrefixArc c m j (arcIntervalPoint hm i t)) =
      segment ℝ (cyclicPrefixArc c m j (arcIntervalPoint hm i 0))
        (cyclicPrefixArc c m j (arcIntervalPoint hm i 1)) := by
  let r : Fin n := finCycle j ⟨i.val,i.isLt.trans hmn⟩
  have hv (t : unitInterval) : cyclicPrefixArc c m j (arcIntervalPoint hm i t) = c (cyclicIntervalPoint r t) :=
    cyclicPrefixArc_piece hm hmn c j i t
  rw [show (fun t : unitInterval => cyclicPrefixArc c m j (arcIntervalPoint hm i t)) =
    (fun t : unitInterval => c (cyclicIntervalPoint r t)) from funext hv,hseg,hv 0,hv 1,cyclicIntervalPoint_seam]

end LinePackings
