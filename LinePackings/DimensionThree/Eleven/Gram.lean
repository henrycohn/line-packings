module

public import LinePackings.DimensionThree.Eleven.Construction
public import LinePackings.DimensionThree.Eleven.RootBounds
public import LinePackings.DimensionThree.Eleven.PentagonCosineValues
public import LinePackings.Congruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The exact eleven-line Gram matrix in the order used for local isolation -/

@[expose] public section

namespace LinePackings

/-- The pole, outer ring, and inner ring Gram blocks in their original order. -/
noncomputable def elevenNaturalGram (c : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  let a := elevenLatitude c
  let H := Real.sqrt (1-a^2)*Real.sqrt (1-c^2)
  Fin.cons (Fin.cons 1 (Fin.append (fun _ : Fin 5 => a) (fun _ : Fin 5 => c)))
    (Fin.append
      (fun i : Fin 5 => Fin.cons a (Fin.append
        (fun j : Fin 5 => a^2+(Real.sqrt (1-a^2))^2*pentagonEvenCosines i j)
        (fun j : Fin 5 => a*c+H*pentagonOddCosines i j)))
      (fun i : Fin 5 => Fin.cons c (Fin.append
        (fun j : Fin 5 => a*c+H*pentagonOddCosines j i)
        (fun j : Fin 5 => c^2+(Real.sqrt (1-c^2))^2*pentagonEvenCosines i j))))

theorem gram_elevenLines (c : ℝ) :
    gram (elevenLines c) = elevenNaturalGram c := by
  have hp (i : Fin 5) :
      inner ℝ (elevenLines c 0) (elevenLines c (Fin.castAdd 5 i).succ) = elevenLatitude c := by
    rw [elevenLines_pole,elevenLines_outer,inner_vector3]
    ring
  ext i j
  change inner ℝ (elevenLines c i) (elevenLines c j) = elevenNaturalGram c i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [elevenLines_pole,inner_vector3]
      norm_num [elevenNaturalGram]
    · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
      · intro k
        simpa only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_left] using hp k
      · intro k
        simpa only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_right]
          using elevenLines_pole_inner k
  · refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i
      · intro k
        rw [real_inner_comm,hp]
        simp only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_left]
      · intro k
        rw [real_inner_comm,elevenLines_pole_inner]
        simp only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_right]
    · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i
      · intro k
        refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
        · intro l
          rw [elevenLines_outer,elevenLines_outer,inner_latitude,← pow_two,
            pentagon_even_cosine_values]
          simp only [elevenNaturalGram,Fin.cons_succ,Fin.append_left]
          ring
        · intro l
          rw [elevenLines_outer,elevenLines_inner,inner_latitude,pentagon_odd_cosine_values]
          simp only [elevenNaturalGram,Fin.cons_succ,Fin.append_left,Fin.append_right]
          ring
      · intro k
        refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
        · intro l
          rw [real_inner_comm,elevenLines_outer,elevenLines_inner,inner_latitude,
            pentagon_odd_cosine_values]
          simp only [elevenNaturalGram,Fin.cons_succ,Fin.append_left,Fin.append_right]
          ring
        · intro l
          rw [elevenLines_inner,elevenLines_inner,inner_latitude,← pow_two,
            show (2*(k : ℝ)+1)*Real.pi/5-(2*(l : ℝ)+1)*Real.pi/5 =
              2*(k : ℝ)*Real.pi/5-2*(l : ℝ)*Real.pi/5 by ring,
            pentagon_even_cosine_values]
          simp only [elevenNaturalGram,Fin.cons_succ,Fin.append_right]
          ring

/-- Source order: `(P,z0,z2,z1,z3,z4,y2,-y3,-y1,y4,y0)`, before signs. -/
def elevenOrder : Equiv.Perm (Fin 11) where
  toFun := ![0,1,3,2,4,5,8,9,7,10,6]
  invFun := ![0,1,3,2,4,5,10,8,6,7,9]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def elevenSigns : Fin 11 → ℝ := ![1,1,1,1,1,1,1,-1,-1,1,1]

theorem elevenSigns_eq (i : Fin 11) : elevenSigns i = 1 ∨ elevenSigns i = -1 := by
  fin_cases i <;> norm_num [elevenSigns]

noncomputable def elevenOrderedLines (c : ℝ) : Configuration 3 11 :=
  fun i => elevenSigns i • elevenLines c (elevenOrder i)

noncomputable def elevenGram (c : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  fun i j => elevenSigns i*elevenSigns j*elevenNaturalGram c (elevenOrder i) (elevenOrder j)

theorem congruent_elevenOrderedLines (c : ℝ) :
    Congruent (elevenLines c) (elevenOrderedLines c) :=
  (congruent_reindex (elevenLines c) elevenOrder).trans
    (congruent_signs (elevenLines c ∘ elevenOrder) elevenSigns elevenSigns_eq)

theorem elevenOrderedLines_unit {c : ℝ} (hc : IsRoot11 c) (i : Fin 11) :
    ‖elevenOrderedLines c i‖ = 1 := by
  unfold elevenOrderedLines
  rcases elevenSigns_eq i with h | h <;>
    simp only [h,one_smul,neg_one_smul,norm_neg,elevenLines_unit hc]

theorem coherence_elevenOrderedLines {c : ℝ} (hc : IsRoot11 c) :
    coherence (elevenOrderedLines c) = c :=
  (congruent_elevenOrderedLines c).coherence_eq.symm.trans (coherence_elevenLines hc)

theorem gram_elevenOrderedLines (c : ℝ) :
    gram (elevenOrderedLines c) = elevenGram c := by
  ext i j
  change inner ℝ (elevenSigns i • elevenLines c (elevenOrder i))
    (elevenSigns j • elevenLines c (elevenOrder j)) = _
  rw [real_inner_smul_left,real_inner_smul_right]
  have h := congrArg (fun G => G (elevenOrder i) (elevenOrder j)) (gram_elevenLines c)
  change inner ℝ (elevenLines c (elevenOrder i)) (elevenLines c (elevenOrder j)) = _ at h
  rw [h]
  unfold elevenGram
  ring

theorem elevenGram_seed {c : ℝ} (hc : IsRoot11 c) :
    elevenGram c 0 1 = elevenLatitude c ∧ elevenGram c 0 2 = elevenLatitude c ∧
      elevenGram c 1 2 = -c := by
  have h := eleven_outer_diagonal hc
  have ha := elevenLatitude_bounds hc
  have hr : (Real.sqrt (1-(elevenLatitude c)^2))^2 = 1-(elevenLatitude c)^2 :=
    Real.sq_sqrt (by nlinarith only [ha.1,ha.2])
  refine ⟨?_,?_,?_⟩
  · norm_num [elevenGram,elevenOrder,elevenSigns]
    change elevenNaturalGram c 0 (Fin.castAdd 5 (0 : Fin 5)).succ = _
    simp only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_left]
  · norm_num [elevenGram,elevenOrder,elevenSigns]
    change elevenNaturalGram c 0 (Fin.castAdd 5 (2 : Fin 5)).succ = _
    simp only [elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,Fin.append_left]
  · norm_num [elevenGram,elevenOrder,elevenSigns]
    change elevenNaturalGram c (Fin.castAdd 5 (0 : Fin 5)).succ (Fin.castAdd 5 (2 : Fin 5)).succ = _
    simp only [elevenNaturalGram,Fin.cons_succ,Fin.append_left]
    change (elevenLatitude c)^2+(Real.sqrt (1-(elevenLatitude c)^2))^2*
      (-((1+Real.sqrt 5)/4)) = -c
    rw [hr]
    nlinarith only [h]

end LinePackings
