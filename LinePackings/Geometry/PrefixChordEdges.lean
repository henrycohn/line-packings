module

public import LinePackings.Geometry.PrefixChordCircles
public import LinePackings.Geometry.Topology.CyclicIntervalTranslations
import Mathlib.Tactic.Linarith

/-! # Every original edge parameter on a closed prefix polygon

All old integer marks and entire unit edge intervals keep their original
parameters. The last full interval is the actual chord, including both joins.
Thus the new circle is again a marked straight polygon in the same plane.
-/

public section

namespace LinePackings

theorem range_lineMap_unitInterval (u v : ℂ) :
    Set.range (fun t : unitInterval => AffineMap.lineMap u v (t : ℝ)) = segment ℝ u v := by
  change Set.range ((AffineMap.lineMap u v : ℝ → ℂ) ∘ (Subtype.val : unitInterval → ℝ)) = _
  rw [Set.range_comp,Subtype.range_coe_subtype]
  exact (segment_eq_image_lineMap ℝ u v).symm

theorem prefix_chord_circle_vertices {n m : ℕ}
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)) (i : Fin (m+1)) :
    F (cyclicIntervalPoint i 0) =
      c ((((i.val : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0) := by
  rw [cyclicIntervalPoint_zero]
  apply hleft
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩

theorem prefix_chord_circle_old_edge {n m : ℕ} (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (i : Fin (m+1)) (hi : i.val < m) (t : unitInterval) :
    F (cyclicIntervalPoint i t) =
      c (cyclicIntervalPoint (finCycle j ⟨i.val,hi.trans hmn⟩) t) := by
  have hbound : (i.val : ℝ)+(t : ℝ) ∈ Set.Icc 0 (m : ℝ) := by
    have hiR : (i.val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    exact ⟨add_nonneg (Nat.cast_nonneg _) t.property.1,by linarith only [hiR,t.property.2]⟩
  have h := hleft ((i.val : ℝ)+(t : ℝ)) hbound
  rw [cyclicIntervalPoint_zero] at h
  have hs := cyclicIntervalPoint_finCycle j (⟨i.val,hi.trans hmn⟩ : Fin n) t
  exact h.trans (congrArg c hs).symm

theorem prefix_chord_circle_straight_edges {n m : ℕ} (hmn : m < n)
    (c : AddCircle (n : ℝ) → ℂ) (j : Fin n)
    (hseg : ∀ i, Set.range (fun t : unitInterval => c (cyclicIntervalPoint i t)) =
      segment ℝ (c (cyclicIntervalPoint i 0))
        (c (cyclicIntervalPoint (finRotate n i) 0)))
    (F : AddCircle ((m+1 : ℕ) : ℝ) → ℂ)
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), F (x : AddCircle ((m+1 : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F (((m : ℝ)+t : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) =
        AffineMap.lineMap (c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0))
          (c (cyclicIntervalPoint j 0)) t) :
    ∀ i, Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
      segment ℝ (F (cyclicIntervalPoint i 0))
        (F (cyclicIntervalPoint (finRotate (m+1) i) 0)) := by
  intro i
  by_cases hi : i.val < m
  · let r : Fin n := finCycle j ⟨i.val,hi.trans hmn⟩
    have hval (t : unitInterval) : F (cyclicIntervalPoint i t) = c (cyclicIntervalPoint r t) :=
      prefix_chord_circle_old_edge hmn c j F hleft i hi t
    have h0 := hval 0
    have h1 := hval 1
    simp only [cyclicIntervalPoint_seam] at h1
    calc
      Set.range (fun t : unitInterval => F (cyclicIntervalPoint i t)) =
          Set.range (fun t : unitInterval => c (cyclicIntervalPoint r t)) := congrArg Set.range (funext hval)
      _ = segment ℝ (c (cyclicIntervalPoint r 0)) (c (cyclicIntervalPoint (finRotate n r) 0)) := hseg r
      _ = _ := congrArg₂ (segment ℝ) h0.symm h1.symm
  · have hilast : i = Fin.last m := Fin.ext (by change i.val = m; omega)
    subst i
    let u := c (((m : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0)
    let v := c (cyclicIntervalPoint j 0)
    have hval (t : unitInterval) : F (cyclicIntervalPoint (Fin.last m) t) =
        AffineMap.lineMap u v (t : ℝ) := hclose (t : ℝ) t.property
    have h0 : F (cyclicIntervalPoint (Fin.last m) 0) = u :=
      (hval 0).trans (AffineMap.lineMap_apply_zero u v)
    have h1 : F (cyclicIntervalPoint (finRotate (m+1) (Fin.last m)) 0) = v := by
      have h := hval 1
      rw [cyclicIntervalPoint_seam] at h
      exact h.trans (AffineMap.lineMap_apply_one u v)
    calc
      Set.range (fun t : unitInterval => F (cyclicIntervalPoint (Fin.last m) t)) =
          Set.range (fun t : unitInterval => AffineMap.lineMap u v (t : ℝ)) := congrArg Set.range (funext hval)
      _ = segment ℝ u v := range_lineMap_unitInterval u v
      _ = _ := congrArg₂ (segment ℝ) h0.symm h1.symm

end LinePackings
