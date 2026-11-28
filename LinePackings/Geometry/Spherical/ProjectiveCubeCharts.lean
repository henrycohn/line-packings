module

public import LinePackings.Geometry.Gram.RankThreeIntervals
public import LinePackings.Geometry.SeedNormalization
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-! # Three closed square charts covering every projective line -/

@[expose] public section
namespace LinePackings.ProjectiveCube
open ScaledIntervals RankThreeGram

/-- The selected coordinate equals one. The others are the two chart variables. -/
noncomputable def raw (axis : Fin 3) (p : Fin 2 → ℝ) : Space 3 :=
  WithLp.toLp 2 (axis.insertNth (α := fun _ => ℝ) 1 p)

theorem raw_axis (axis : Fin 3) (p : Fin 2 → ℝ) : raw axis p axis = 1 := by
  change axis.insertNth (α := fun _ => ℝ) 1 p axis = 1
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) axis 1 p
theorem raw_other (axis : Fin 3) (p : Fin 2 → ℝ) (j : Fin 2) :
    raw axis p (axis.succAbove j) = p j := by
  change axis.insertNth (α := fun _ => ℝ) 1 p (axis.succAbove j) = p j
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) axis 1 p j

theorem exists_representative (x : Space 3) (hx : ‖x‖ = 1) :
    ∃ (bit : Bool) (axis : Fin 3) (p : Fin 2 → ℝ), (∀ j, |p j| ≤ 1) ∧
      signValue bit • x = NormedSpace.normalize (raw axis p) := by
  obtain ⟨a,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun i => |x i|) Finset.univ_nonempty
  have ha : x a ≠ 0 := by
    intro hz
    have h0 : x = 0 := by
      ext i
      apply abs_eq_zero.mp
      exact le_antisymm (by simpa [hz] using hmax i (Finset.mem_univ i)) (abs_nonneg _)
    simp [h0] at hx
  let bit := decide (x a < 0)
  let y := signValue bit • x
  have hy (i : Fin 3) : y i = signValue bit * x i := rfl
  have hs : ∀ i, |y i| = |x i| := by
    intro i
    rw [hy,abs_mul]
    cases bit <;> simp [signValue]
  have hpos : 0 < y a := by
    rw [hy]
    by_cases hn : x a < 0
    · simp [bit,hn,signValue]
    · simpa [bit,hn,signValue] using lt_of_le_of_ne (le_of_not_gt hn) ha.symm
  let p (i : Fin 2) := y (a.succAbove i) / y a
  have hr : raw a p = (y a)⁻¹ • y := by
    ext i
    induction i using Fin.succAboveCases a with
    | x => rw [raw_axis]; change 1 = (y a)⁻¹*y a; exact (inv_mul_cancel₀ hpos.ne').symm
    | p j => rw [raw_other]; change y (a.succAbove j)/y a = (y a)⁻¹*y (a.succAbove j); rw [div_eq_inv_mul]
  have hunit : ‖y‖ = 1 := by
    dsimp only [y]
    cases bit <;> simp [signValue,hx]
  refine ⟨bit,a,p,?_,?_⟩
  · intro j
    change |y (a.succAbove j)/y a| ≤ 1
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← abs_of_pos hpos,hs,hs]
    exact hmax _ (Finset.mem_univ _)
  · rw [hr,NormedSpace.normalize_smul_of_pos (inv_pos.mpr hpos),NormedSpace.normalize_eq_self_of_norm_eq_one hunit]

structure Cell where
  axis : Fin 3
  first : Bounds
  second : Bounds
  deriving DecidableEq

def Cell.Locates (c : Cell) (x : Space 3) : Prop :=
  ∃ p : Fin 2 → ℝ, Contains c.first (p 0) ∧ Contains c.second (p 1) ∧
    x = NormedSpace.normalize (raw c.axis p)

def root (a : Fin 3) : Cell := ⟨a,(-scale,scale),(-scale,scale)⟩

theorem in_roots (x : Space 3) (hx : ‖x‖ = 1) :
    ∃ bit a, (root a).Locates (signValue bit • x) := by
  obtain ⟨bit,a,p,hp,hy⟩ := exists_representative x hx
  have h (j : Fin 2) : Contains (-(scale:ℤ),scale) (p j) := by
    simpa only [Contains,RationalBounds.Mem,interval,value_neg,value_scale,Rat.cast_neg,Rat.cast_one] using abs_le.mp (hp j)
  exact ⟨bit,a,p,h 0,h 1,hy⟩

def Cell.left (c : Cell) (vertical : Bool) (m : ℤ) : Cell :=
  if vertical then {c with second := (c.second.1,m)} else {c with first := (c.first.1,m)}

def Cell.right (c : Cell) (vertical : Bool) (m : ℤ) : Cell :=
  if vertical then {c with second := (m,c.second.2)} else {c with first := (m,c.first.2)}

theorem Cell.split_covers {c : Cell} {x : Space 3} (h : c.Locates x) (vertical : Bool) (m : ℤ) :
    (c.left vertical m).Locates x ∨ (c.right vertical m).Locates x := by
  obtain ⟨p,hu,hv,hx⟩ := h
  cases vertical
  · rcases le_total (p 0) (value m : ℝ) with hl | hr
    · exact Or.inl ⟨p,⟨hu.1,hl⟩,hv,hx⟩
    · exact Or.inr ⟨p,⟨hr,hu.2⟩,hv,hx⟩
  · rcases le_total (p 1) (value m : ℝ) with hl | hr
    · exact Or.inl ⟨p,hu,⟨hv.1,hl⟩,hx⟩
    · exact Or.inr ⟨p,hu,⟨hr,hv.2⟩,hx⟩

end LinePackings.ProjectiveCube
