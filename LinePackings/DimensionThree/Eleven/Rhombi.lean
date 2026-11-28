module

public import LinePackings.DimensionThree.Eleven.RhombiAngles
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rigidity of the five-rhombus equations for eleven lines

The five angles `p` at the inner ring determine the other corner
`qᵢ = 2π − pᵢ₋₁ − pᵢ`. For equal residuals, their differences solve a
linear system up to the errors in approximating the adjacent-angle
function by a line of slope `-43/40`. The first row of the inverse of
the resulting circulant matrix is `(-120,1840,-120,-120,1840)/4067`.
Its absolute row sum is less than one. The scalar mean-value estimates
then give injectivity and invariance of a solution under cyclic shift.
-/

@[expose] public section
namespace LinePackings.ElevenRhombi
open Real

noncomputable def remainingAngle (p : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  2 * π - p (i+4) - p i

noncomputable def residual (c : ℝ) (p : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  partnerAngle c (p i) + partnerAngle c (remainingAngle p i) +
    partnerAngle c (remainingAngle p (i+1)) - p (i+2) - p (i+3)

/-- These closed intervals contain the angle domain of the terminal map. -/
def angleDomain (c : ℝ) : Set (Fin 5 → ℝ) :=
  {p | ∀ i, p i ∈ Set.Icc 0 (2*triangleAngle c) ∧
    remainingAngle p i ∈ Set.Icc (π/2) (2*triangleAngle c)}

private noncomputable def linearPart (d : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (43/40) * (d (i+4) + d i + d (i+1)) - d (i+2) - d (i+3)

private theorem inverse_row (d : Fin 5 → ℝ) (i : Fin 5) :
    4067*d i = -120*linearPart d i + 1840*linearPart d (i+1) -
      120*linearPart d (i+2) - 120*linearPart d (i+3) + 1840*linearPart d (i+4) := by
  simp only [linearPart, add_assoc, Fin.reduceAdd, add_zero]
  ring

/-- Two solutions of any fixed residual on the angle domain agree. -/
theorem residual_injOn {c : ℝ} (hc : 69/100 < c) (hc1 : c ≤ 1) :
    (angleDomain c).InjOn (residual c) := by
  intro p hp u hu heq
  let d (i : Fin 5) := p i - u i
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => |d i|) Finset.univ_nonempty
  let M := |d j|
  have hM (i) : |p i - u i| ≤ M := hj i (Finset.mem_univ i)
  have hq (i) : |remainingAngle p i - remainingAngle u i| ≤ 2*M := by
    rw [show remainingAngle p i - remainingAngle u i = -((p (i+4)-u (i+4)) + (p i-u i)) by
      unfold remainingAngle; ring, abs_neg]
    exact (abs_add_le ..).trans (by linarith only [hM (i+4), hM i])
  have e₁ (i) : |partnerAngle c (p i)-partnerAngle c (u i)+(43/40)*(p i-u i)| ≤
      (39/100)*M := by
    have h := partnerAngle_error hc hc1 (l := 0) (by norm_num) (hp i).1 (hu i).1
    simp only [not_le.mpr (half_pos pi_pos), ite_false] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hM i) (by norm_num))
  have e₂ (i) : |partnerAngle c (remainingAngle p i)-partnerAngle c (remainingAngle u i) +
      (43/40)*(remainingAngle p i - remainingAngle u i)| ≤ (3/10)*M := by
    have h := partnerAngle_error hc hc1 (half_pos pi_pos).le (hp i).2 (hu i).2
    simp only [le_refl, ite_true] at h
    linarith only [h, hq i]
  have row (i : Fin 5) : |linearPart d i| ≤ (99/100)*M := by
    obtain ⟨p₁,p₂⟩ := abs_le.mp (e₁ i)
    obtain ⟨q₁,q₂⟩ := abs_le.mp (e₂ i)
    obtain ⟨r₁,r₂⟩ := abs_le.mp (e₂ (i+1))
    have eq := congrFun heq i
    have wrap : i+1+4 = i := by rw [add_assoc]; exact add_zero i
    simp only [residual,remainingAngle,wrap] at eq q₁ q₂ r₁ r₂
    apply abs_le.mpr
    dsimp only [linearPart,d]
    constructor <;> linarith only [eq,p₁,p₂,q₁,q₂,r₁,r₂]
  have hj' : |4067*d j| ≤ 4040*((99/100)*M) := by
    rw [inverse_row]
    obtain ⟨a,a'⟩ := abs_le.mp (row j)
    obtain ⟨b,b'⟩ := abs_le.mp (row (j+1))
    obtain ⟨e,e'⟩ := abs_le.mp (row (j+2))
    obtain ⟨f,f'⟩ := abs_le.mp (row (j+3))
    obtain ⟨g,g'⟩ := abs_le.mp (row (j+4))
    exact abs_le.mpr ⟨by linarith only [a',b,e',f',g], by linarith only [a,b',e,f,g']⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4067)] at hj'
  have hzero : M ≤ 0 := by linarith only [hj']
  funext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hM i).trans hzero))

/-- In a solution of the three rings of vertex equations, the five inner
angles agree and each pole angle is exactly one fifth of a full turn. -/
theorem pole_angles_eq {c : ℝ} (hc : 69/100 < c) (hc1 : c ≤ 1)
    (p q β r : Fin 5 → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 (2*triangleAngle c))
    (hq : ∀ i, q i ≤ 2*triangleAngle c)
    (hβ : ∀ i, β i = partnerAngle c (p i))
    (hr : ∀ i, r i = partnerAngle c (q i))
    (hP : ∑ i, β i = 2*π)
    (hY : ∀ i, p (i+4)+p i+q i = 2*π)
    (hZ : ∀ i, β i+r i+r (i+1)+q (i+3) = 2*π) :
    (∀ i, p i = p 0) ∧ ∀ i, β i = 2*π/5 := by
  have qeq (i) : remainingAngle p i = q i := by
    unfold remainingAngle
    linarith only [hY i]
  have hD : p ∈ angleDomain c := by
    intro i
    refine ⟨hp i, ?_, (qeq i).trans_le (hq i)⟩
    dsimp only [remainingAngle]
    linarith only [(hp (i+4)).2, (hp i).2, triangleAngle_lt_three_pi_div_eight hc]
  have zero (i : Fin 5) : residual c p i = 0 := by
    have hy := hY (i+3)
    have shift : i+3+4 = i+2 := by rw [add_assoc]; rfl
    rw [shift] at hy
    simp only [residual, qeq, ← hβ, ← hr]
    linarith only [hy, hZ i]
  let u (i : Fin 5) := p (i+1)
  have shiftQ (i) : remainingAngle u i = remainingAngle p (i+1) := by
    simp only [u, remainingAngle, add_right_comm i 4 1]
  have hu : u ∈ angleDomain c := fun i => ⟨(hD (i+1)).1, shiftQ i ▸ (hD (i+1)).2⟩
  have equal : residual c u = residual c p := by
    funext i
    have shiftR : residual c u i = residual c p (i+1) := by
      simp only [residual,u,shiftQ,add_right_comm i 2 1,add_right_comm i 3 1]
    rw [shiftR,zero,zero]
  have cyclic (i : Fin 5) : p (i+1) = p i := congrFun (residual_injOn hc hc1 hu hD equal) i
  have constant (i : Fin 5) : p i = p 0 := by
    have h₁ : p 1 = p 0 := cyclic 0
    have h₂ : p 2 = p 0 := (cyclic 1).trans h₁
    have h₃ : p 3 = p 0 := (cyclic 2).trans h₂
    have h₄ : p 4 = p 0 := (cyclic 3).trans h₃
    fin_cases i <;> first | rfl | assumption
  have allβ (i) : β i = partnerAngle c (p 0) := (hβ i).trans (congrArg _ (constant i))
  have total : (5:ℝ) * partnerAngle c (p 0) = 2*π := by simpa only [allβ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using hP
  exact ⟨constant, fun i => (allβ i).trans (by linarith only [total])⟩

end LinePackings.ElevenRhombi
