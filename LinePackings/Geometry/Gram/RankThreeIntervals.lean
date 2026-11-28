module

public import LinePackings.Geometry.Gram.RankThreeGram
public import LinePackings.Arithmetic.ScaledCircleSeed
import Mathlib.Tactic.Linarith

/-! # Outward-rounded scalar contractions using two reference vectors -/

@[expose] public section

namespace LinePackings.RankThreeGram
open ScaledIntervals
open ScaledGramReplay (quotient)

abbrev Contains (a : Bounds) (x : ℝ) := RationalBounds.Mem (interval a) x

theorem ordered_of_contains {a : Bounds} {x : ℝ} (h : Contains a x) : a.1 ≤ a.2 :=
  value_le.mp (Rat.cast_le.mp (h.1.trans h.2))

private theorem one_mem : Contains (point 1) 1 := by
  rw [Contains,interval_point]
  norm_num [RationalBounds.Mem]

private theorem contains_sub {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (sub a b) (x-y) := by
  simpa only [Contains,interval_sub] using RationalBounds.mem_subInterval hx hy
private theorem contains_add {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x+y) := by
  simpa only [Contains,interval_add] using RationalBounds.mem_addInterval hx hy
private theorem contains_mul {a b : Bounds} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (mul a b) (x*y) := by
  simpa only [Contains,interval_mul] using RationalBounds.mem_mulInterval hx hy
private theorem contains_square {a : Bounds} {x : ℝ} (hx : Contains a x) :
    Contains (square a) (x^2) := by
  simpa only [Contains,interval_square] using RationalBounds.mem_squareInterval hx
theorem contains_inter {a b : Bounds} {x : ℝ} (ha : Contains a x) (hb : Contains b x) :
    Contains (inter a b) x := by
  simpa only [Contains,interval_inter] using RationalBounds.mem_intersectInterval ha hb
private theorem contains_div {a b : Bounds} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) (h : 0 < b.1) : Contains (quotient a b) (x/y) := by
  rw [Contains,ScaledCircleSeed.interval_quotient]
  exact CircleEnclosures.mem_divInterval hx hy (value_zero ▸ value_lt.mpr h)

def determinantBound (d c a b : Bounds) :=
  sub (mul d (sub (point 1) (square a))) (square (sub b (mul c a)))

def height (d c a b : Bounds) := root (inter (determinantBound d c a b) (determinantBound d c b a))

private theorem abs_height {p q x : Space 3} {c a b : Bounds}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hc : Contains c (inner ℝ p q))
    (ha : Contains a (inner ℝ p x)) (hb : Contains b (inner ℝ q x))
    (hd : 1-(inner ℝ p q)^2 ≠ 0) :
    ∃ v, height (sub (point 1) (square c)) c a b = some v ∧ Contains v |tripleDet p q x| := by
  let d := sub (point 1) (square c)
  let z := inter (determinantBound d c a b) (determinantBound d c b a)
  have hden := contains_sub one_mem (contains_square hc)
  have member {a b : Bounds} {s t : ℝ} (hs : Contains a s) (ht : Contains b t) :
      Contains (determinantBound d c a b) ((1-(inner ℝ p q)^2)*(1-s^2)-(t-inner ℝ p q*s)^2) :=
    contains_sub (contains_mul hden (contains_sub one_mem (contains_square hs)))
      (contains_square (contains_sub ht (contains_mul hc hs)))
  have h₁ := height_sq p q x hp hq hx hd
  have hs : inner ℝ q p = inner ℝ p q := real_inner_comm p q
  have h₂ := height_sq q p x hq hp hx (hs ▸ hd)
  rw [hs,tripleDet_swap_left,neg_sq] at h₂
  have hz : Contains z ((tripleDet p q x)^2) := contains_inter (h₁ ▸ member ha hb) (h₂ ▸ member hb ha)
  have hu : (0 : ℤ) ≤ z.2 := value_le.mp (by
    rw [value_zero]
    exact Rat.cast_nonneg.mp ((sq_nonneg _).trans hz.2))
  have he : ∃ v, root z = some v := by simp [root,ordered_of_contains hz,hu]
  obtain ⟨v,hv⟩ := he
  exact ⟨v,hv,by simpa only [Real.sqrt_sq_eq_abs] using mem_root hv hz (sq_nonneg _)⟩

def merge (a b : Bounds) : Bounds :=
  if a.2 < a.1 then b else if b.2 < b.1 then a else (min a.1 b.1,max a.2 b.2)

private theorem contains_merge {a b : Bounds} {x : ℝ} (h : Contains a x ∨ Contains b x) :
    Contains (merge a b) x := by
  unfold merge
  split
  next hbad => exact h.resolve_left (fun ha => hbad.not_ge (ordered_of_contains ha))
  next =>
    split
    next hbad => exact h.resolve_right (fun hb => hbad.not_ge (ordered_of_contains hb))
    next =>
      rcases h with h | h
      · exact RationalBounds.weaken h (value_le.mpr (min_le_left ..)) (value_le.mpr (le_max_left ..))
      · exact RationalBounds.weaken h (value_le.mpr (min_le_right ..)) (value_le.mpr (le_max_right ..))

/-- A known sign restricts the product of oriented heights. An unknown
sign takes the hull of the surviving intersections with the current entry. -/
def SignAllows (s : Option Bool) (x : ℝ) : Prop :=
  match s with
  | none => True
  | some true => x ≤ 0
  | some false => 0 ≤ x

def contract (old c a b u v : Bounds) (sign : Option Bool) : Bounds :=
  let d := sub (point 1) (square c)
  if 0 < d.1 then
    match height d c a b, height d c u v with
    | some x, some y =>
      let h := mul x y
      let av := mul a u
      let t := mul (sub b (mul c a)) (sub v (mul c u))
      let pos := inter old (add av (quotient (add t h) d))
      let neg := inter old (add av (quotient (sub t h) d))
      match sign with
      | some true => neg
      | some false => pos
      | none => merge neg pos
    | _,_ => (1,0)
  else old

theorem contains_contract {p q x y : Space 3} {old c a b u v : Bounds} {sign : Option Bool}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : Contains old (inner ℝ x y)) (hc : Contains c (inner ℝ p q))
    (ha : Contains a (inner ℝ p x)) (hb : Contains b (inner ℝ q x))
    (hu : Contains u (inner ℝ p y)) (hv : Contains v (inner ℝ q y))
    (hs : SignAllows sign (tripleDet p q x * tripleDet p q y)) :
    Contains (contract old c a b u v sign) (inner ℝ x y) := by
  let d := sub (point 1) (square c)
  by_cases h : 0 < d.1
  · have hden := contains_sub one_mem (contains_square hc)
    have hr : (0 : ℝ) < (value d.1 : ℚ) := Rat.cast_pos.mpr (value_zero ▸ value_lt.mpr h)
    have hd : 1-(inner ℝ p q)^2 ≠ 0 := (hr.trans_le hden.1).ne'
    obtain ⟨s,h₁,hs₁⟩ := abs_height hp hq hx hc ha hb hd
    obtain ⟨t,h₂,hs₂⟩ := abs_height hp hq hy hc hu hv hd
    have hab := contains_mul ha hu
    have hm := contains_mul (contains_sub hb (contains_mul hc ha)) (contains_sub hv (contains_mul hc hu))
    have hh := contains_mul hs₁ hs₂
    rw [← abs_mul] at hh
    have f := product_identity p q x y hp hq hd
    have eqn : inner ℝ x y = inner ℝ p x * inner ℝ p y +
        ((inner ℝ q x-inner ℝ p q*inner ℝ p x)*(inner ℝ q y-inner ℝ p q*inner ℝ p y) +
          tripleDet p q x*tripleDet p q y)/(1-(inner ℝ p q)^2) := by
      field_simp [hd]
      linear_combination f
    have positive (sg : 0 ≤ tripleDet p q x*tripleDet p q y) := by
      rw [abs_of_nonneg sg] at hh
      exact contains_inter ho (eqn ▸ contains_add hab (contains_div (contains_add hm hh) hden h))
    have negative (sg : tripleDet p q x*tripleDet p q y ≤ 0) := by
      rw [abs_of_nonpos sg] at hh
      have H := contains_sub hm hh
      rw [sub_neg_eq_add] at H
      exact contains_inter ho (eqn ▸ contains_add hab (contains_div H hden h))
    simp only [contract,show 0 < (sub (point 1) (square c)).1 from h,ite_true,h₁,h₂]
    cases sign with
    | some sg => cases sg <;> first | exact positive hs | exact negative hs
    | none =>
      apply contains_merge
      rcases le_total (tripleDet p q x*tripleDet p q y) 0 with hl | hr
      · exact Or.inl (negative hl)
      · exact Or.inr (positive hr)
  · simpa only [contract,show ¬0 < (sub (point 1) (square c)).1 from h,ite_false] using ho

end LinePackings.RankThreeGram
