module

public import LinePackings.Certificates.Geometry.StressFourCycle
public import LinePackings.Geometry.CheckedFourCycles

/-! # Evaluating the second variation on a signed four-cycle of a packing -/

@[expose] public section

namespace LinePackings.SignedFourCycle

/-- The sum of the four contact second derivatives (with unit edge
weights) in the original representatives. -/
noncomputable def secondVariation {N : ℕ} (q : SignedFourCycle N) (X V : Configuration 3 N) : ℝ :=
  ∑ i : Fin 4, let j := finRotate 4 i
    2 * inner ℝ (X (q.label i)) (X (q.label j)) * inner ℝ (V (q.label i)) (V (q.label j)) -
      (coherence X)^2 * (‖V (q.label i)‖^2 + ‖V (q.label j)‖^2)

private theorem norm_lifts {N : ℕ} (q : SignedFourCycle N) (V : Configuration 3 N) (i : Fin 4) :
    ‖q.lifts V i‖ = ‖V (q.label i)‖ := by
  simp only [lifts,liftedPoint]
  split <;> simp

private theorem inner_lifts_mul {N : ℕ} (q : SignedFourCycle N) (X V : Configuration 3 N) (i j : Fin 4) :
    inner ℝ (q.lifts X i) (q.lifts X j) * inner ℝ (q.lifts V i) (q.lifts V j) =
      inner ℝ (X (q.label i)) (X (q.label j)) * inner ℝ (V (q.label i)) (V (q.label j)) := by
  rw [q.inner_lifts,q.inner_lifts]
  rcases signValue_unit (q.sheet i) with ha | ha <;> rcases signValue_unit (q.sheet j) with hb | hb <;>
    simp only [ha,hb,gram,Matrix.gram_apply] <;> ring

/-- On an actual signed contact four-cycle at the exceptional coherence the
second variation is nonpositive. Equality on tangent velocities fixes
a single angular velocity on the four original (independently signed) lines. -/
theorem Matches.exceptional_stress {N : ℕ} {q : SignedFourCycle N}
    {p : Fin N → Fin N → Option Bool} (hm : q.Matches p true) (X V : Configuration 3 N)
    (hu : ∀ i, ‖X i‖ = 1) (hr : RealizesSignedGraph X (coherence X) p)
    (hc : (coherence X)^2 = 1/2) (ht : ∀ i, inner ℝ (X i) (V i) = 0) :
    q.secondVariation X V ≤ 0 ∧ (q.secondVariation X V = 0 →
      ∃ axis : Space 3, ∀ i, V (q.label i) = spaceCross axis (X (q.label i))) := by
  let x := q.lifts X
  let u := q.lifts V
  let c := coherence X
  have h01 : inner ℝ (x 0) (x 1) = c := hm.step hr 0
  have h12 : inner ℝ (x 1) (x 2) = c := hm.step hr 1
  have h23 : inner ℝ (x 2) (x 3) = c := hm.step hr 2
  have h30 : inner ℝ (x 3) (x 0) = -c := hm.step hr 3
  have hq : q.secondVariation X V = -negativeFourStressForm c u := by
    unfold secondVariation
    have move (i j : Fin 4) :
        2 * inner ℝ (X (q.label i)) (X (q.label j)) * inner ℝ (V (q.label i)) (V (q.label j)) =
        2 * inner ℝ (x i) (x j) * inner ℝ (u i) (u j) := by
      rw [mul_assoc,mul_assoc,q.inner_lifts_mul]
    simp_rw [move,← q.norm_lifts V]
    rw [Fin.sum_univ_four]
    change (2 * inner ℝ (x 0) (x 1) * inner ℝ (u 0) (u 1) - c^2 * (‖u 0‖^2 + ‖u 1‖^2)) +
      (2 * inner ℝ (x 1) (x 2) * inner ℝ (u 1) (u 2) - c^2 * (‖u 1‖^2 + ‖u 2‖^2)) +
      (2 * inner ℝ (x 2) (x 3) * inner ℝ (u 2) (u 3) - c^2 * (‖u 2‖^2 + ‖u 3‖^2)) +
      (2 * inner ℝ (x 3) (x 0) * inner ℝ (u 3) (u 0) - c^2 * (‖u 3‖^2 + ‖u 0‖^2)) = _
    rw [h01,h12,h23,h30,show c^2=1/2 from hc,negativeFourStressForm,
      real_inner_comm (u 0) (u 1),real_inner_comm (u 2) (u 3)]
    ring
  rw [hq]
  refine ⟨neg_nonpos.mpr (negativeFourStressForm_nonneg hc u),fun h => ?_⟩
  have htan (i : Fin 4) : inner ℝ (x i) (u i) = 0 := by
    cases h : q.sheet i <;> simp [x,u,lifts,liftedPoint,h,ht]
  obtain ⟨a,ha⟩ := negativeFourStressForm_zero_gives_axis hc x u (q.lifts_unit hu)
    ((real_inner_comm _ _).trans h01) h12 ((real_inner_comm _ _).trans h23) h30 htan (neg_eq_zero.mp h)
  refine ⟨a,fun i => ?_⟩
  have h := ha i
  cases hsheet : q.sheet i
  · simpa only [x,u,lifts,liftedPoint,hsheet,Bool.false_eq_true,ite_false] using h
  · simp only [x,u,lifts,liftedPoint,hsheet,ite_true] at h
    have hneg (v : Space 3) : spaceCross a (-v) = -spaceCross a v := by
      change WithLp.toLp 2 ((crossProduct a.ofLp) (-v.ofLp)) = _
      rw [map_neg]; rfl
    rw [hneg,neg_inj] at h
    exact h

end LinePackings.SignedFourCycle
