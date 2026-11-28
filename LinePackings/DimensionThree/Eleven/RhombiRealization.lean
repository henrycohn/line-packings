module

public import LinePackings.DimensionThree.Eleven.RhombiFaces
public import LinePackings.DimensionThree.Eleven.RingRealization
import LinePackings.Geometry.Contact.LiftedContacts
import Mathlib.Tactic.FinCases

/-! # Realizing the eleven-line terminal map

The signed edges specify all four sides of each of the ten rhombi.
Their diagonal bounds follow from the coherence of the entire packing.
The vertex turns give equal pole angles, after which the two-circle
intersection theorem fixes the outer pentagon and its latitude.
-/

@[expose] public section
namespace LinePackings.ElevenRhombi
open SphericalRhombus InnerProductGeometry

private abbrev innerSlot (i : Fin 5) : Fin 11 := (Fin.castAdd 5 i).succ
private abbrev outerSlot (i : Fin 5) : Fin 11 := (Fin.natAdd 5 i).succ

private def poleLabels (i : Fin 5) : Fin 4 → LiftedVertex 11 :=
  ![(0,false), (innerSlot i,false), (outerSlot i,false), (innerSlot (i+1),false)]

private def outerLabels (i : Fin 5) : Fin 4 → LiftedVertex 11 :=
  ![(innerSlot i,false), (outerSlot i,false), (outerSlot (i+2),true), (outerSlot (i+4),false)]

private theorem grouped_inner (P : Space 3) (y z : Fin 5 → Space 3) (i : Fin 5) :
    (Fin.cons P (Fin.append y z) : Configuration 3 11) (innerSlot i) = y i := by
  simp only [innerSlot,Fin.cons_succ,Fin.append_left]

private theorem grouped_outer (P : Space 3) (y z : Fin 5 → Space 3) (i : Fin 5) :
    (Fin.cons P (Fin.append y z) : Configuration 3 11) (outerSlot i) = z i := by
  simp only [outerSlot,Fin.cons_succ,Fin.append_right]

private theorem poleFace_eq_lift (P : Space 3) (y z : Fin 5 → Space 3) (i : Fin 5) :
    poleFace P y z i = liftedPoint (Fin.cons P (Fin.append y z)) ∘ poleLabels i := by
  funext j
  fin_cases j
  · rfl
  · exact (grouped_inner P y z i).symm
  · exact (grouped_outer P y z i).symm
  · exact (grouped_inner P y z (i+1)).symm

private theorem outerFace_eq_lift (P : Space 3) (y z : Fin 5 → Space 3) (i : Fin 5) :
    outerFace y z i = liftedPoint (Fin.cons P (Fin.append y z)) ∘ outerLabels i := by
  funext j
  fin_cases j
  · exact (grouped_inner P y z i).symm
  · exact (grouped_outer P y z i).symm
  · exact congrArg Neg.neg (grouped_outer P y z (i+2)).symm
  · exact (grouped_outer P y z (i+4)).symm

private theorem rhombus_of_lift {N : ℕ} {X : Configuration 3 N} (hX : IsLinePacking X)
    {c : ℝ} (hbound : coherence X ≤ c) {x : Configuration 3 4} {L : Fin 4 → LiftedVertex N}
    (hL : Function.Injective L) (h : x = liftedPoint X ∘ L)
    (hs : ∀ j : Fin 4, inner ℝ (x j) (x (j+1)) = c) :
    IsRhombus x c ∧ ∀ j : Fin 4, inner ℝ (x j) (x (j+2)) ≤ c := by
  subst x
  refine ⟨⟨fun j => norm_liftedPoint hX.1 _, hs, (liftedPoint_injective hX).comp hL⟩, fun j => ?_⟩
  exact (liftedPoint_inner_le_coherence hX.1 (hL.ne (show j ≠ j+2 from
    (show ∀ i : Fin 4, i ≠ i+2 by decide) j))).trans hbound

/-- A competitive signed realization of the two five-rhombus rings, with
their indicated facial turns at the vertices, is the prescribed code. -/
theorem realization_of_face_turns {c r : ℝ} (hr : IsRoot11 r) (hc : c ∈ Set.Ioo (69/100:ℝ) 1)
    {P : Space 3} {y z : Fin 5 → Space 3}
    (hpacking : IsLinePacking (Fin.cons P (Fin.append y z)))
    (hbound : coherence (Fin.cons P (Fin.append y z)) ≤ c)
    (hpy : ∀ i, inner ℝ P (y i) = c)
    (hyz : ∀ i, inner ℝ (y i) (z i) = c)
    (hyzNext : ∀ i : Fin 5, inner ℝ (y (i+1)) (z i) = c)
    (hzz : ∀ i : Fin 5, inner ℝ (z i) (z (i+2)) = -c)
    (hP : ∑ i, corner (poleFace P y z i) c 0 = 2*Real.pi)
    (hY : ∀ i, corner (poleFace P y z (i+4)) c 3 + corner (poleFace P y z i) c 1 +
      corner (outerFace y z i) c 0 = 2*Real.pi)
    (hZ : ∀ i, corner (poleFace P y z i) c 2 + corner (outerFace y z i) c 1 +
      corner (outerFace y z (i+1)) c 3 + corner (outerFace y z (i+3)) c 2 = 2*Real.pi) :
    c = r ∧ Congruent (Fin.cons P (Fin.append y z)) (elevenLines r) := by
  have hA (i : Fin 5) : IsRhombus (poleFace P y z i) c ∧
      ∀ j : Fin 4, inner ℝ (poleFace P y z i j) (poleFace P y z i (j+2)) ≤ c := by
    apply rhombus_of_lift hpacking hbound
      ((show ∀ k : Fin 5, Function.Injective (poleLabels k) by decide) i) (poleFace_eq_lift _ _ _ i)
    intro j
    fin_cases j
    · exact hpy i
    · exact hyz i
    · exact (real_inner_comm _ _).trans (hyzNext i)
    · exact (real_inner_comm _ _).trans (hpy (i+1))
  have hB (i : Fin 5) : IsRhombus (outerFace y z i) c ∧
      ∀ j : Fin 4, inner ℝ (outerFace y z i j) (outerFace y z i (j+2)) ≤ c := by
    apply rhombus_of_lift hpacking hbound
      ((show ∀ k : Fin 5, Function.Injective (outerLabels k) by decide) i) (outerFace_eq_lift P _ _ i)
    intro j
    fin_cases j
    · exact hyz i
    · change inner ℝ (z i) (-z (i+2)) = c
      rw [inner_neg_right,hzz,neg_neg]
    · change inner ℝ (-z (i+2)) (z (i+4)) = c
      have h := hzz (i+2)
      rw [add_assoc, show (2+2:Fin 5) = 4 from rfl] at h
      rw [inner_neg_left,h,neg_neg]
    · change inner ℝ (z (i+4)) (y i) = c
      have h := hyzNext (i+4)
      rw [add_assoc, show (4+1:Fin 5) = 0 from rfl, add_zero] at h
      exact (real_inner_comm _ _).trans h
  have angles := pole_angles_of_face_turns hc _ _ hA hB hP hY hZ
  let X : Configuration 3 11 := Fin.cons P (Fin.append y z)
  have h₀ : X 0 = P := Fin.cons_zero _ _
  have h₁ (i) : X (innerSlot i) = y i := grouped_inner P y z i
  have h₂ (i) : X (outerSlot i) = z i := grouped_outer P y z i
  refine ElevenRing.realization_of_equal_pole_angles hr hc (h₀ ▸ hpacking.1 0)
    (fun i => h₁ i ▸ hpacking.1 _) (fun i => h₂ i ▸ hpacking.1 _) ?_ ?_ hpy hyz hyzNext (hzz 0) ?_
  · intro i j hij
    by_contra ne
    exact (hpacking.2 (innerSlot i) (innerSlot j)
      ((show Function.Injective innerSlot by decide).ne ne)).1 ((h₁ i).trans (hij.trans (h₁ j).symm))
  · intro i
    rw [← h₀,← h₂ i]
    exact (hpacking.2 0 (outerSlot i) (Fin.succ_ne_zero _).symm).1
  · intro i
    exact (angle_comm _ _).trans (angles i)

end LinePackings.ElevenRhombi
