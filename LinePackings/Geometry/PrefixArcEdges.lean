module

public import LinePackings.Geometry.Topology.ArcIntervalReversal
public import LinePackings.Geometry.Topology.CyclicIntervalTranslations

/-! # Every original and closing edge of an arc-cut polygon

The old prefix keeps each entire unit edge parameter. The closing interval
keeps each entire piece of the supplied arc, including all internal joins.
Consequently both kinds of edges have their exact straight segment images.
-/

public section

namespace LinePackings

theorem prefix_arc_circle_old_edge {n m l : ℕ} (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (F : AddCircle ((m+l : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (i : Fin (m+l)) (hi : i.val < m) (t : unitInterval) :
    F (cyclicIntervalPoint i t) = c (cyclicIntervalPoint (finCycle j ⟨i.val,hi.trans hmn⟩) t) := by
  have hbound : (i.val : ℝ)+(t : ℝ) ∈ Set.Icc 0 (m : ℝ) := by
    have hiR : (i.val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    exact ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,by linarith only [hiR,t.property.2]⟩
  have h := hleft ((i.val : ℝ)+(t : ℝ)) hbound
  rw [cyclicIntervalPoint_zero] at h
  exact h.trans (congrArg c (cyclicIntervalPoint_finCycle j ⟨i.val,hi.trans hmn⟩ t)).symm

theorem prefix_arc_circle_closing_edge {m l : ℕ} (hl : 0 < l)
    (B : unitInterval → ℂ) (F : AddCircle ((m+l : ℕ) : ℝ) → ℂ)
    (hclose : ∀ t : unitInterval,
      F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = B t)
    (i : Fin l) (t : unitInterval) :
    F (cyclicIntervalPoint (⟨m+i.val,by omega⟩ : Fin (m+l)) t) = B (arcIntervalPoint hl i t) := by
  have h := hclose (arcIntervalPoint hl i t)
  rw [arcIntervalPoint_val,← mul_div_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl))] at h
  change F (((((m+i.val : ℕ) : ℝ)+(t : ℝ)) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = _
  have harg : ((m+i.val : ℕ) : ℝ)+(t : ℝ) = (m : ℝ)+((i.val : ℝ)+(t : ℝ)) := by
    rw [Nat.cast_add,add_assoc]
  exact (congrArg (fun x : ℝ => F (x : AddCircle ((m+l : ℕ) : ℝ))) harg).trans h

theorem prefix_arc_circle_straight_edges {n m l : ℕ} (hl : 0 < l) (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0)) (c (cyclicIntervalPoint (finRotate n i) 0)))
    (B : unitInterval → ℂ)
    (hBseg : ∀ i : Fin l, Set.range (fun t : unitInterval => B (arcIntervalPoint hl i t)) =
      segment ℝ (B (arcIntervalPoint hl i 0)) (B (arcIntervalPoint hl i 1)))
    (F : AddCircle ((m+l : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+l : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hclose : ∀ t : unitInterval,
      F (((m : ℝ)+(l : ℝ)*(t : ℝ) : ℝ) : AddCircle ((m+l : ℕ) : ℝ)) = B t) :
    ∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
      segment ℝ (F (cyclicIntervalPoint i 0)) (F (cyclicIntervalPoint (finRotate (m+l) i) 0)) := by
  intro i
  by_cases hi : i.val < m
  · let r : Fin n := finCycle j ⟨i.val,hi.trans hmn⟩
    have hv (t : unitInterval) : F (cyclicIntervalPoint i t) = c (cyclicIntervalPoint r t) :=
      prefix_arc_circle_old_edge hmn c j F hleft i hi t
    rw [← cyclicIntervalPoint_seam]
    rw [show (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
      (fun t : unitInterval => c (cyclicIntervalPoint r t)) from funext hv,
      hseg,hv 0,hv 1,cyclicIntervalPoint_seam]
  · let r : Fin l := ⟨i.val-m,by omega⟩
    have hir : i = (⟨m+r.val,by omega⟩ : Fin (m+l)) := Fin.ext (by dsimp [r]; omega)
    have hv (t : unitInterval) : F (cyclicIntervalPoint i t) = B (arcIntervalPoint hl r t) := by
      rw [hir]
      exact prefix_arc_circle_closing_edge hl B F hclose r t
    rw [← cyclicIntervalPoint_seam]
    rw [show (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
      (fun t : unitInterval => B (arcIntervalPoint hl r t)) from funext hv,
      hBseg,hv 0,hv 1]

end LinePackings
