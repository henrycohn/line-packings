module

public import LinePackings.Geometry.Circles.CircleEnclosures
public import LinePackings.Geometry.Gram.GramCertificates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Adding an enclosed representative to a circle reconstruction -/

@[expose] public section

namespace LinePackings.CircleEnclosures

open RationalBounds

variable {N : ℕ}

structure PackingBox (N : ℕ) where
  gram : GramCertificates.Box N
  vectors : Fin N → Option VectorBox

def PackingBox.Mem (B : PackingBox N) (X : Configuration 3 N) (c : ℝ) : Prop :=
  B.gram.Mem X c ∧ ∀ i V, B.vectors i = some V → V.Mem (X i)

inductive Update (N : ℕ) where
  | invalid
  | excluded
  | enclosed (box : PackingBox N)

def Update.Sound (result : Update N) (X : Configuration 3 N) (c : ℝ) : Prop :=
  match result with
  | .invalid => True
  | .excluded => False
  | .enclosed B => B.Mem X c

def PackingBox.empty (G : GramCertificates.Box N) : PackingBox N := ⟨G,fun _ => none⟩

theorem PackingBox.mem_empty {G : GramCertificates.Box N} {X : Configuration 3 N} {c : ℝ}
    (h : G.Mem X c) : (PackingBox.empty G).Mem X c :=
  ⟨h,fun _ _ hnone => by contradiction⟩

def unitBox (V : VectorBox) : VectorBox := fun i => intersectInterval (V i) (-1,1)

def normSquareBox (V : VectorBox) : Interval :=
  addInterval (addInterval (squareInterval (V 0)) (squareInterval (V 1))) (squareInterval (V 2))

private theorem norm_sq_eq_sum_coordinates (x : Space 3) :
    ‖x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
  have h := inner_vector3_left (x 0) (x 1) (x 2) x
  rw [vector3_coordinates,real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

private theorem abs_coordinate_le_one {x : Space 3} (hx : ‖x‖ = 1) (i : Fin 3) : |x i| ≤ 1 := by
  have h := norm_sq_eq_sum_coordinates x
  rw [hx,one_pow] at h
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  fin_cases i
  · change (x 0)^2 ≤ 1
    linarith only [h,sq_nonneg (x 1),sq_nonneg (x 2)]
  · change (x 1)^2 ≤ 1
    linarith only [h,sq_nonneg (x 0),sq_nonneg (x 2)]
  · change (x 2)^2 ≤ 1
    linarith only [h,sq_nonneg (x 0),sq_nonneg (x 1)]

theorem mem_unitBox {V : VectorBox} {x : Space 3} (hv : V.Mem x) (hx : ‖x‖ = 1) : (unitBox V).Mem x := by
  intro i
  apply mem_intersectInterval (hv i)
  simpa only [Mem,Rat.cast_neg,Rat.cast_one] using abs_le.mp (abs_coordinate_le_one hx i)

theorem mem_normSquareBox {V : VectorBox} {x : Space 3} (hv : V.Mem x) : Mem (normSquareBox V) (‖x‖^2) := by
  rw [norm_sq_eq_sum_coordinates]
  exact mem_addInterval (mem_addInterval (mem_squareInterval (hv 0)) (mem_squareInterval (hv 1)))
    (mem_squareInterval (hv 2))

def PackingBox.newEntry (B : PackingBox N) (i : Fin N) (V : VectorBox) (j : Fin N) : Interval :=
  match B.vectors j with
  | none => B.gram.entry i j
  | some W => intersectInterval (B.gram.entry i j) (dotBox V W)

private theorem PackingBox.mem_newEntry {B : PackingBox N} {X : Configuration 3 N} {c : ℝ}
    (hB : B.Mem X c) {i : Fin N} {V : VectorBox} (hV : V.Mem (X i)) (j : Fin N) :
    RationalBounds.Mem (B.newEntry i V j) (LinePackings.gram X i j) := by
  cases hW : B.vectors j with
  | none => simpa only [PackingBox.newEntry,hW] using hB.1.2 i j
  | some W => simpa only [PackingBox.newEntry,hW] using
      mem_intersectInterval (hB.1.2 i j) (mem_dotBox hV (hB.2 j W hW))

def PackingBox.insert (B : PackingBox N) (pattern : Fin N → Fin N → Option Bool)
    (i : Fin N) (V : VectorBox) : Update N :=
  if (B.vectors i).isSome then .invalid else
    let W := unitBox V
    let norm := normSquareBox W
    let bound := B.newEntry i W
    if norm.2 < 1 ∨ 1 < norm.1 ∨ (∃ j : Fin N, (bound j).2 < (bound j).1) ∨
       (∃ j : Fin N, i ≠ j ∧ pattern i j = none ∧
         (B.gram.coherence.2 ≤ (bound j).1 ∨ (bound j).2 ≤ -B.gram.coherence.2)) then .excluded
    else .enclosed ⟨⟨B.gram.coherence,fun a b =>
      if a = i then bound b else if b = i then bound a else B.gram.entry a b⟩,
      fun j => if j = i then some W else B.vectors j⟩

theorem PackingBox.insert_sound {B : PackingBox N} {X : Configuration 3 N} {c : ℝ}
    {pattern : Fin N → Fin N → Option Bool} (hpack : ∀ i, ‖X i‖ = 1)
    (hreal : RealizesSignedGraph X c pattern) (hB : B.Mem X c)
    {i : Fin N} {V : VectorBox} (hV : V.Mem (X i)) : (B.insert pattern i V).Sound X c := by
  have hW := mem_unitBox hV (hpack i)
  have hnorm := mem_normSquareBox hW
  rw [hpack i,one_pow] at hnorm
  have hNew (j : Fin N) := PackingBox.mem_newEntry hB hW j
  simp only [PackingBox.insert]
  split
  · trivial
  split
  · rename_i hbad
    rcases hbad with hlo | hhi | hwidth | hstrict
    · exact (not_le_of_gt (by exact_mod_cast hlo : ((normSquareBox (unitBox V)).2 : ℝ) < 1)) hnorm.2
    · exact (not_le_of_gt (by exact_mod_cast hhi : 1 < ((normSquareBox (unitBox V)).1 : ℝ))) hnorm.1
    · obtain ⟨j,hj⟩ := hwidth
      exact not_mem_of_width_neg hj (hNew j)
    · obtain ⟨j,hij,hNone,hbad⟩ := hstrict
      have h := hreal i j hij
      rw [hNone] at h
      obtain ⟨hl,hu⟩ := abs_lt.mp (show |LinePackings.gram X i j| < c from h)
      rcases hbad with hbad | hbad
      · exact (not_le_of_gt hu) (hB.1.1.2.trans ((Rat.cast_le.mpr hbad).trans (hNew j).1))
      · have h' := (hNew j).2.trans (Rat.cast_le.mpr hbad)
        rw [Rat.cast_neg] at h'
        exact (not_le_of_gt hl) (h'.trans (neg_le_neg hB.1.1.2))
  · refine ⟨⟨hB.1.1,?_⟩,?_⟩
    · intro a b
      dsimp only
      by_cases ha : a = i
      · subst a
        simpa only [ite_true] using hNew b
      by_cases hb : b = i
      · subst b
        simpa only [ite_eq_right ha,ite_true,LinePackings.gram,Matrix.gram_apply,
          real_inner_comm (X a) (X i)] using hNew a
      · simpa only [ite_eq_right ha,ite_eq_right hb] using hB.1.2 a b
    · intro j Z hZ
      dsimp only at hZ
      by_cases hj : j = i
      · subst j
        simp only [ite_true,Option.some.injEq] at hZ
        exact hZ ▸ hW
      · exact hB.2 _ _ (by simpa only [ite_eq_right hj] using hZ)

end LinePackings.CircleEnclosures
