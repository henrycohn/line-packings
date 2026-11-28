module

public import LinePackings.Geometry.Topology.SplitDiskCharts
public import LinePackings.Geometry.Topology.CyclicCutIndices

/-! # The disk gluing theorem on the original natural marked periods

This is a change of period notation, retaining every original real arc
parameter and the complete last marked intervals. The actual polygon
induction supplies all charts and the exact filled intersection internally.
-/

public section

namespace LinePackings

theorem exists_marked_disk_chart_of_split {n m q : ℕ} (hsum : m+q = n) (hm : 0 < m) (hq : 0 < q)
    (C₁ C₂ : Set ℂ) (c : AddCircle (n : ℝ) → ℂ) (v : AddCircle (n : ℝ))
    (c₁ : AddCircle ((m+1 : ℕ) : ℝ) → ℂ) (c₂ : AddCircle ((q+1 : ℕ) : ℝ) → ℂ)
    (E₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₁) (E₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₂)
    (hE₁ : ∀ x, (E₁ (standardDiskBoundaryPoint ((m+1 : ℕ) : ℝ) (by positivity) x)).val = c₁ x)
    (hE₂ : ∀ x, (E₂ (standardDiskBoundaryPoint ((q+1 : ℕ) : ℝ) (by positivity) x)).val = c₂ x)
    (hinter : C₁ ∩ C₂ = Set.range (fun t : unitInterval => c₁ (cyclicIntervalPoint (Fin.last m) t)))
    (hreverse : ∀ t : unitInterval, c₁ (cyclicIntervalPoint (Fin.last m) t) =
      c₂ (cyclicIntervalPoint (Fin.last q) (unitInterval.symm t)))
    (hleft : ∀ x ∈ Set.Icc 0 (m : ℝ), c₁ (x : AddCircle ((m+1 : ℕ) : ℝ)) =
      c ((x : AddCircle (n : ℝ))+v))
    (hright : ∀ x ∈ Set.Icc 0 (q : ℝ), c₂ (x : AddCircle ((q+1 : ℕ) : ℝ)) =
      c (((x+(m : ℝ) : ℝ) : AddCircle (n : ℝ))+v)) :
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(C₁ ∪ C₂),
      ∀ x, (E (standardDiskBoundaryPoint (n : ℝ) (by exact_mod_cast (show n ≠ 0 by omega)) x)).val = c x := by
  subst n
  have hmperiod : ((m+1 : ℕ) : ℝ) = (m : ℝ)+1 := by rw [Nat.cast_add,Nat.cast_one]
  have hqperiod : ((q+1 : ℕ) : ℝ) = (q : ℝ)+1 := by rw [Nat.cast_add,Nat.cast_one]
  have hperiod : ((m+q : ℕ) : ℝ) = (m : ℝ)+(q : ℝ) := Nat.cast_add m q
  have hmp : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hqp : ((q+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hp : ((m+q : ℕ) : ℝ) ≠ 0 := by positivity
  change (∀ x, (E₁ (standardDiskBoundaryPoint ((m+1 : ℕ) : ℝ) hmp x)).val = c₁ x) at hE₁
  change (∀ x, (E₂ (standardDiskBoundaryPoint ((q+1 : ℕ) : ℝ) hqp x)).val = c₂ x) at hE₂
  change ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(C₁ ∪ C₂),
    ∀ x, (E (standardDiskBoundaryPoint ((m+q : ℕ) : ℝ) hp x)).val = c x
  simp only [cyclicIntervalPoint,Fin.val_last] at hinter hreverse
  revert hE₁ hE₂ hinter hreverse hleft hright
  revert E₁ E₂
  revert c₁ c₂
  revert c v
  revert hmp hqp hp
  rw [hmperiod,hqperiod,hperiod]
  intro hmp hqp hp c v c₁ c₂ E₁ E₂ hinter hreverse hleft hright hE₁ hE₂
  exact exists_clocked_disk_chart_of_split (m : ℝ) (q : ℝ)
    (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hq) C₁ C₂ c v c₁ c₂ E₁ E₂ hE₁ hE₂ hinter hreverse hleft hright

end LinePackings
