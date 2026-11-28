module

public import LinePackings.Geometry.Spherical.ProjectiveCubeCharts
public import LinePackings.Arithmetic.ScaledCircleIntersection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Exact cell rejections for one or two isolated projective lines -/

@[expose] public section
namespace LinePackings.ProjectiveCube
open ScaledIntervals RankThreeGram

abbrev Vec := Fin 3 → Bounds

def Vec.Encloses (a : Vec) (v : Space 3) := ∀ i, Contains (a i) (v i)

def Cell.box (c : Cell) : Vec := c.axis.insertNth (α := fun _ => Bounds) (point 1) ![c.first,c.second]

def dotBox (a b : Vec) : Bounds :=
  add (add (mul (a 0) (b 0)) (mul (a 1) (b 1))) (mul (a 2) (b 2))

def normBox (a : Vec) : Bounds := add (add (square (a 0)) (square (a 1))) (square (a 2))

theorem Cell.encloses_raw {c : Cell} {p : Fin 2 → ℝ} (hx : Contains c.first (p 0))
    (hy : Contains c.second (p 1)) : c.box.Encloses (raw c.axis p) := by
  intro i
  induction i using Fin.succAboveCases c.axis with
  | x =>
    rw [raw_axis]
    simp [Cell.box,Contains,interval_point,RationalBounds.Mem]
  | p j =>
    rw [raw_other]
    simp only [Cell.box,Fin.insertNth_apply_succAbove]
    fin_cases j <;> first | exact hx | exact hy

theorem dot_mem {a b : Vec} {x y : Space 3} (hx : a.Encloses x) (hy : b.Encloses y) :
    Contains (dotBox a b) (inner ℝ x y) := by
  have h := CircleEnclosures.mem_dotBox (V := fun i => interval (a i)) (W := fun i => interval (b i)) hx hy
  simpa only [Contains,dotBox,interval_add,interval_mul,CircleEnclosures.dotBox] using h

theorem norm_mem {a : Vec} {x : Space 3} (h : a.Encloses x) : Contains (normBox a) (‖x‖^2) := by
  have he : ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
    calc
      _ = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
      _ = _ := by
        rw [PiLp.inner_apply]
        simp [Fin.sum_univ_succ,pow_two,add_assoc]
  rw [he]
  simpa only [Contains,normBox,interval_add,interval_square] using
    RationalBounds.mem_addInterval (RationalBounds.mem_addInterval (RationalBounds.mem_squareInterval (h 0))
      (RationalBounds.mem_squareInterval (h 1))) (RationalBounds.mem_squareInterval (h 2))

private theorem raw_norm_pos (a : Fin 3) (p : Fin 2 → ℝ) : 0 < ‖raw a p‖ := by
  apply norm_pos_iff.mpr
  intro h
  have he := raw_axis a p
  simp [h] at he

private theorem dot_raw {a : Fin 3} {p : Fin 2 → ℝ} {z : Space 3}
    (hz : z = NormedSpace.normalize (raw a p)) (y : Space 3) :
    inner ℝ y (raw a p) = ‖raw a p‖ * inner ℝ y z := by
  rw [hz,NormedSpace.normalize,real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (raw_norm_pos a p).ne',one_mul]

def rejectsCore (cell : Cell) (core : Vec) (c : Bounds) : Bool :=
  decide (0 ≤ (sub (square (dotBox core cell.box)) (mul (square c) (normBox cell.box))).1)

theorem Cell.core_impossible {cell : Cell} {z y : Space 3} {core : Vec} {c : Bounds} {v : ℝ}
    (hz : cell.Locates z) (hy : core.Encloses y) (hc : Contains c v) (hslack : |inner ℝ y z| < v)
    (h : rejectsCore cell core c = true) : False := by
  obtain ⟨p,ha,hb,he⟩ := hz
  have hr := cell.encloses_raw ha hb
  have hd := dot_mem hy hr
  have hn := norm_mem hr
  have hI := RationalBounds.mem_subInterval (RationalBounds.mem_squareInterval hd)
    (RationalBounds.mem_mulInterval (RationalBounds.mem_squareInterval hc) hn)
  simp only [← interval_square,← interval_mul,← interval_sub] at hI
  have hl : (0:ℝ) ≤ _ := Rat.cast_nonneg.mpr (value_zero ▸ value_le.mpr (of_decide_eq_true h))
  have hbnd := hl.trans hI.1
  have hs := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _ |>.trans hslack.le)).mpr hslack
  rw [sq_abs] at hs
  rw [dot_raw he y,mul_pow] at hbnd
  have := mul_lt_mul_of_pos_left hs (sq_pos_of_pos (raw_norm_pos cell.axis p))
  linarith only [this,hbnd,mul_comm (v^2) (‖raw cell.axis p‖^2)]

def rejectsPair (a b : Cell) (c : Bounds) : Bool :=
  decide (0 < (sub (square (dotBox a.box b.box)) (mul (mul (square c) (normBox a.box)) (normBox b.box))).1)

theorem Cell.pair_impossible {a b : Cell} {x y : Space 3} {c : Bounds} {v : ℝ}
    (hx : a.Locates x) (hy : b.Locates y) (hc : Contains c v) (hsep : |inner ℝ x y| ≤ v)
    (h : rejectsPair a b c = true) : False := by
  obtain ⟨p,ha,hb,he⟩ := hx
  obtain ⟨q,hd,hf,hg⟩ := hy
  have hx' := a.encloses_raw ha hb
  have hy' := b.encloses_raw hd hf
  have hI := RationalBounds.mem_subInterval (RationalBounds.mem_squareInterval (dot_mem hx' hy'))
    (RationalBounds.mem_mulInterval (RationalBounds.mem_mulInterval (RationalBounds.mem_squareInterval hc) (norm_mem hx'))
      (norm_mem hy'))
  simp only [← interval_square,← interval_mul,← interval_sub] at hI
  have hl : (0:ℝ) < _ := Rat.cast_pos.mpr (value_zero ▸ value_lt.mpr (of_decide_eq_true h))
  have hbnd := hl.trans_le hI.1
  have hs := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hsep)).mpr hsep
  rw [sq_abs] at hs
  have hh : inner ℝ (raw a.axis p) (raw b.axis q) = ‖raw b.axis q‖*(‖raw a.axis p‖*inner ℝ x y) := by
    rw [dot_raw hg,real_inner_comm y (raw a.axis p),dot_raw he,real_inner_comm x y]
  rw [hh,mul_pow,mul_pow] at hbnd
  have hbnd' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg ‖raw a.axis p‖)) (sq_nonneg ‖raw b.axis q‖)
  linarith only [hbnd,hbnd',show v^2*‖raw a.axis p‖^2*‖raw b.axis q‖^2 =
    ‖raw b.axis q‖^2*(‖raw a.axis p‖^2*v^2) by ring]

end LinePackings.ProjectiveCube
