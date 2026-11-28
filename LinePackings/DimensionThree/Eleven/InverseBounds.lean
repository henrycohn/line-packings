module

public import LinePackings.DimensionThree.Eleven.InverseData
public import LinePackings.Optimality.StressRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual residual and signed-row bounds for the eleven-line reference -/

@[expose] public section

namespace LinePackings.ElevenInverseBounds

open Matrix ElevenStress ElevenInverseData

noncomputable def approxInverse : Matrix (RigidityColumn 11) (RigidityRow 11 20) ℝ :=
  MatrixIntervalResidual.scaled inverse denominator

theorem residual_bound (r : ElevenRoot) (i : RigidityColumn 11) :
    (∑ j, |((1 : Matrix (RigidityColumn 11) (RigidityColumn 11) ℝ)-
      approxInverse*ElevenFrameMatrix.matrix r) i j|) ≤ 1/1024 := by
  exact MatrixIntervalResidual.row_bound (ElevenFrameMatrix.matrix r)
    ElevenFrameMatrix.lower ElevenFrameMatrix.upper inverse (R := 1024)
    (by norm_num [denominator]) (by norm_num [ElevenFrameMatrix.scale]) (by norm_num)
    (ElevenFrameMatrix.entry_bounds r) (fun i => (residual_strict_check i).le) i

theorem residual_bound_lt (r : ElevenRoot) (i : RigidityColumn 11) :
    (∑ j, |((1 : Matrix (RigidityColumn 11) (RigidityColumn 11) ℝ)-
      approxInverse*ElevenFrameMatrix.matrix r) i j|) < 1/1024 := by
  exact MatrixIntervalResidual.row_bound_strict (ElevenFrameMatrix.matrix r)
    ElevenFrameMatrix.lower ElevenFrameMatrix.upper inverse (R := 1024)
    (by norm_num [denominator]) (by norm_num [ElevenFrameMatrix.scale]) (by norm_num)
    (ElevenFrameMatrix.entry_bounds r) residual_strict_check i

theorem coefficient_cast (i : RigidityColumn 11) (b : Bool) (k : RigidityRow 11 20) :
    (coefficient i b k : ℝ) = (direction b:ℝ)*approxInverse i k := by
  simp only [coefficient, approxInverse, MatrixIntervalResidual.scaled,
    Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Int.cast_mul]
  ring

theorem weight_bounds (r : ElevenRoot) (e : Fin 20) :
    (weightLower e:ℝ)/100000000 ≤ weight r.val e ∧
      weight r.val e ≤ (weightUpper e:ℝ)/100000000 := by
  have h := PolynomialCertificate.value_mem_interval (weightCoefficients e)
    (357217248697/500000000000) (142886899479/200000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root11_narrow r.property).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root11_narrow r.property).2])
  have hl := (Rat.cast_le (K := ℝ)).mpr (weight_lower_check e)
  have hu := (Rat.cast_le (K := ℝ)).mpr (weight_upper_check e)
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at hl hu
  exact ⟨hl.trans h.1, h.2.trans hu⟩

theorem incidence_cast (a : Fin 20 → ℚ) (i : Fin 11) :
    ((∑ e, a e*((if i=edgeLeft e then 1 else 0)+(if i=edgeRight e then 1 else 0)) : ℚ):ℝ) =
      stressDegree edgeLeft edgeRight (fun e => (a e:ℝ)) i := by
  rw [Rat.cast_sum, stressDegree]
  apply Finset.sum_congr rfl
  intro e he
  split_ifs <;> push_cast <;> ring

theorem degree_upper (r : ElevenRoot) (i : Fin 11) :
    stressDegree edgeLeft edgeRight (weight r.val) i ≤ (degreeUpper i:ℝ) := by
  rw [degreeUpper, incidence_cast]
  unfold stressDegree
  apply Finset.sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_right
  · simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using (weight_bounds r e).2
  · split_ifs <;> norm_num

theorem degree_nonneg (r : ElevenRoot) (i : Fin 11) :
    0 ≤ stressDegree edgeLeft edgeRight (weight r.val) i := by
  unfold stressDegree
  apply Finset.sum_nonneg
  intro e he
  apply mul_nonneg (ElevenStress.weight_pos r.property e).le
  split_ifs <;> norm_num

theorem shifted_contact_nonneg (r : ElevenRoot) (i : RigidityColumn 11) (b : Bool) (e : Fin 20) :
    0 ≤ (coefficient i b (.inr (.inl e)):ℝ)+(shift i b:ℝ)*weight r.val e := by
  have h := (Rat.cast_nonneg (K := ℝ)).mpr (shift_positive i b e)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at h
  have hm := mul_le_mul_of_nonneg_left (weight_bounds r e).1
    ((Rat.cast_nonneg (K := ℝ)).mpr (shift_nonneg i b))
  exact h.trans (add_le_add le_rfl hm)

theorem actual_row_bound (r : ElevenRoot) (i : RigidityColumn 11) (b : Bool) (j : Fin 11) :
    (stressDegree edgeLeft edgeRight (fun e => (coefficient i b (.inr (.inl e)):ℝ)) j-
      (coefficient i b (.inl j):ℝ)+(shift i b:ℝ)*(1+r.val)*
        stressDegree edgeLeft edgeRight (weight r.val) j)/2 ≤ (6:ℝ)*(1023/1024) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (row_check i b j)
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_one, incidence_cast] at h
  have hcu : r.val ≤ (142886899479/200000000000:ℝ) := by linarith only [(root11_narrow r.property).2]
  have hprod := mul_le_mul (add_le_add le_rfl hcu)
    (degree_upper r j) (degree_nonneg r j)
    (by norm_num : (0:ℝ) ≤ 1+142886899479/200000000000)
  have hm := mul_le_mul_of_nonneg_left hprod
    ((Rat.cast_nonneg (K := ℝ)).mpr (shift_nonneg i b))
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  exact add_le_add le_rfl (by simpa only [mul_assoc] using hm)

end LinePackings.ElevenInverseBounds
