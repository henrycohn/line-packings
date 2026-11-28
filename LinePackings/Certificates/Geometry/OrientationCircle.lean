module

public import LinePackings.Geometry.TangentTwoStepDeterminant
import LinePackings.Certificates.Geometry.StressOrientation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orientation of three cyclically ordered contact neighbors

The neighbors of a unit vector lie at height `c` on a circle of radius
`√(1-c²)`. Their tangent turns accumulate strictly from zero to `2π`.
The determinant at three positions in this order is the product of the
three positive half-angle sines, times `4c(1-c²)`.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

private theorem determinant_expansion (p a b c : Space 3) (hp : ‖p‖ = 1) :
    tripleDet a b c = inner ℝ p a * tripleDet p b c - inner ℝ p b * tripleDet p a c +
      inner ℝ p c * tripleDet p a b := by
  calc
    _ = inner ℝ p p * tripleDet a b c := by rw [real_inner_self_eq_norm_sq, hp, one_pow, one_mul]
    _ = _ := by
      simp only [← det3_eq_tripleDet, ← dot3_eq_inner, dot3, det3]
      ring

private theorem sin_triangle_sum (a b : ℝ) :
    Real.sin a + Real.sin (b-a) - Real.sin b =
      4 * Real.sin (a/2) * Real.sin ((b-a)/2) * Real.sin (b/2) := by
  have hd : Real.sin b = 2 * Real.sin (b/2) * Real.cos (b/2) := by
    simpa only [mul_div_cancel₀ b (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (b/2)
  rw [Real.sin_add_sin, hd, show (a+(b-a))/2 = b/2 by ring, ← mul_sub, Real.cos_sub_cos]
  rw [show ((a-(b-a))/2+b/2)/2 = a/2 by ring,
    show ((a-(b-a))/2-b/2)/2 = -((b-a)/2) by ring, Real.sin_neg]
  ring

private theorem latitude_determinant {p a b z : Space 3} (hp : ‖p‖ = 1)
    {height θ φ radius : ℝ} (hpa : inner ℝ p a = 0) (ha : ‖a‖ = 1)
    (hθ : inner ℝ a b = Real.cos θ ∧ tripleDet p a b = Real.sin θ)
    (hφ : inner ℝ a z = Real.cos φ ∧ tripleDet p a z = Real.sin φ)
    (hpb : inner ℝ p b = 0) (hpz : inner ℝ p z = 0) :
    tripleDet (height • p + radius • a) (height • p + radius • b) (height • p + radius • z) =
      4 * height * radius ^ 2 * Real.sin (θ/2) * Real.sin ((φ-θ)/2) * Real.sin (φ/2) := by
  have hshift (x y : Space 3) :
      tripleDet p (height • p + radius • x) (height • p + radius • y) =
        radius ^ 2 * tripleDet p x y := by
    rw [tripleDet_cyclic, tripleDet_add_left, tripleDet_smul_left, tripleDet_smul_left,
      tripleDet_self_left, mul_zero, zero_add, tripleDet_cyclic x _ p, tripleDet_add_left,
      tripleDet_smul_left, tripleDet_smul_left, tripleDet_same_first, mul_zero, zero_add,
      tripleDet_cyclic y p x]
    ring
  have hbz : tripleDet p b z = Real.sin (φ-θ) := by
    have h := determinant_expansion a p b z ha
    rw [(real_inner_comm p a).trans hpa, zero_mul, tripleDet_swap_left p a z,
      tripleDet_swap_left p a b, hθ.1, hθ.2, hφ.1, hφ.2] at h
    rw [Real.sin_sub]
    linear_combination h
  rw [determinant_expansion p _ _ _ hp, hshift, hshift, hshift, hbz, hθ.2, hφ.2]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp,
    hpa, hpb, hpz, one_pow, mul_one, mul_zero, add_zero]
  linear_combination height * radius ^ 2 * sin_triangle_sum θ φ

/-- A triple of distinct neighbors, in the order of the positive contact
rotation, has positive determinant. The starting dart of the cycle is arbitrary. -/
theorem positive_contact_neighbor_triple {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) [Fintype (OutgoingContactDart P u)] (hn : 3 ≤ n)
    (w : Fin n ≃ OutgoingContactDart P u) (hw : ∀ i, ρ (w i).val = (w (finRotate n i)).val)
    {j k : Fin n} (hj : 0 < j.val) (hjk : j < k) :
    0 < tripleDet (liftedPoint P.val (w ⟨0, by omega⟩).val.snd)
      (liftedPoint P.val (w j).val.snd) (liftedPoint P.val (w k).val.snd) := by
  let : NeZero n := ⟨by omega⟩
  let idx (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (by omega)⟩
  let E (i : ℕ) := w (idx i)
  let T (i : ℕ) := contactTangent P (E i).val
  let Y (i : ℕ) := liftedPoint P.val (E i).val.snd
  let p := liftedPoint P.val u
  let rad := Real.sqrt (1 - coherence P.val ^ 2)
  have hidx (i : Fin n) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hz : idx 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
  have hsucc (i : ℕ) : idx (i+1) = finRotate n (idx i) := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one']
    change (i+1)%n = (i%n+1%n)%n
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have step (i : ℕ) : ρ (E i).val = (E (i+1)).val := by
    simpa only [E, hsucc] using hw (idx i)
  have ht i : 0 < tripleDet p (T i) (T (i+1)) := by
    simpa only [p, T, (E i).property] using ((hρ _ _).mp (step i)).2.1
  have hp : ‖p‖ = 1 := norm_liftedPoint P.property.1 u
  have hunit i : ‖T i‖ = 1 := norm_contactTangent P _
  have hperp i : inner ℝ p (T i) = 0 := by
    simpa only [p, T, (E i).property] using inner_contactTangent P (E i).val
  let gap (i : ℕ) := Real.arccos (inner ℝ (T i) (T (i+1)))
  let θ (i : ℕ) := ∑ a ∈ Finset.range i, gap a
  have hθ : StrictMono θ := strictMono_nat_of_lt_succ fun i => by
    unfold θ
    rw [Finset.sum_range_succ]
    apply lt_add_of_pos_right
    apply Real.arccos_pos.mpr
    apply (inner_lt_one_iff_real_of_norm_eq_one (hunit i) (hunit (i+1))).mpr
    intro he
    have h := ht i
    rw [← he, tripleDet_self_right] at h
    exact h.false
  have hfull : θ n = 2 * Real.pi := by
    have hu : u ∈ (liftedContactGraph P.val).support :=
      (SimpleGraph.mem_support _).mpr ⟨(E 0).val.snd, by simpa only [(E 0).property] using (E 0).val.adj⟩
    have h := positive_contact_rotation_angle_sum P hc hstar ρ hρ u hu
    rw [← Equiv.sum_comp w] at h
    have same (i : Fin n) : gap i.val =
        Real.arccos (inner ℝ (contactTangent P (w i).val) (contactTangent P (ρ (w i).val))) := by
      simp only [gap, T, E, hsucc, hidx, hw]
    simpa only [θ, ← same, Fin.sum_univ_eq_sum_range] using h
  have bot : θ 0 = 0 := by simp [θ]
  have lo : 0 < θ j.val := bot ▸ hθ hj
  have mid : θ j.val < θ k.val := hθ hjk
  have hi : θ k.val < 2 * Real.pi := hfull ▸ hθ k.isLt
  have polar (i : ℕ) : inner ℝ (T 0) (T i) = Real.cos (θ i) ∧
      tripleDet p (T 0) (T i) = Real.sin (θ i) :=
    inner_and_det_eq_cos_sin_sum_of_positive_tangent_turns hp T hunit hperp ht i
  have hY (i : ℕ) : Y i = coherence P.val • p + rad • T i := by
    simpa only [Y, T, rad, p, (E i).property] using liftedPoint_eq_of_contactTangent P (E i).val
  have hrad : 0 < rad :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ hc.le).mpr P.property.coherence_lt_one))
  have hj' := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ j.val / 2 by linarith only [lo])
    (by linarith only [mid, hi])
  have hk' := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ k.val / 2 by linarith only [lo, mid])
    (by linarith only [hi])
  have hdiff := Real.sin_pos_of_pos_of_lt_pi (show 0 < (θ k.val - θ j.val) / 2 by linarith only [mid])
    (by linarith only [lo, hi])
  have hdet : 0 < tripleDet (Y 0) (Y j.val) (Y k.val) := by
    rw [hY, hY, hY, latitude_determinant hp (hperp 0) (hunit 0) (polar j.val) (polar k.val)
      (hperp j.val) (hperp k.val)]
    positivity
  simpa only [Y, E, hz, hidx] using hdet

end LinePackings.Certificates
