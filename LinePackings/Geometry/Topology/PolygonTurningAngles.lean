module

public import LinePackings.Geometry.Circles.CircleSectorLengths
public import LinePackings.Geometry.Spherical.SphericalAngularLengths
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases

/-! # Turning angles and spherical edge lengths

The open normal sector at a strict planar corner exposes that corner alone.
The sectors thus have disjoint interiors, giving a total angle at most
`2π`. On the sphere, extending each edge to the horizon compares the
perimeter with the sum of the corresponding planar turns.
-/

public section

namespace LinePackings

open InnerProductGeometry
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype ι] in
private theorem strict_corner_support (σ : Equiv.Perm ι) (z u : ι → ℂ) (hinj : Function.Injective z)
    (hli : ∀ i, LinearIndependent ℝ ![u i, u (σ i)])
    (hs : ∀ i j, 0 ≤ inner ℝ (u i) (z j-z i))
    (he : ∀ i, inner ℝ (u i) (z (σ i)-z i) = 0)
    {i j : ι} (hne : j ≠ σ i) {w : ℂ} (hw : w ∈ positivePairSector (u i) (u (σ i))) :
    0 < inner ℝ w (z j-z (σ i)) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hw
  let d := z j-z (σ i)
  have hp : 0 ≤ inner ℝ (u i) d := by
    have h := hs i j
    have h' := he i
    dsimp only [d]
    rw [inner_sub_right] at h h' ⊢
    linarith only [h,h']
  have hq := hs (σ i) j
  change 0 ≤ inner ℝ (u (σ i)) d at hq
  change 0 < inner ℝ (a • u i + b • u (σ i)) d
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  apply lt_of_le_of_ne (add_nonneg (mul_nonneg ha.le hp) (mul_nonneg hb.le hq))
  intro hz
  have hp0 : inner ℝ (u i) d = 0 := by
    by_contra hn
    exact (add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hp (Ne.symm hn))) (mul_nonneg hb.le hq)).ne' hz.symm
  have hq0 : inner ℝ (u (σ i)) d = 0 := by
    rw [hp0,mul_zero,zero_add] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hb.ne'
  have hspan := (hli i).span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
  have hh : Submodule.span ℝ (Set.range ![u i,u (σ i)]) ≤ LinearMap.ker (innerₗ ℂ d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases k
    · exact (real_inner_comm _ _).trans hp0
    · exact (real_inner_comm _ _).trans hq0
  rw [hspan] at hh
  have hd : d = 0 := inner_self_eq_zero.mp (LinearMap.mem_ker.mp (hh (Submodule.mem_top : d ∈ ⊤)))
  exact hne (hinj (sub_eq_zero.mp hd))

theorem sum_angle_le_two_pi_of_supporting_normals (σ : Equiv.Perm ι) (z u : ι → ℂ)
    (hinj : Function.Injective z) (hu : ∀ i, ‖u i‖ = 1)
    (hli : ∀ i, LinearIndependent ℝ ![u i, u (σ i)])
    (hs : ∀ i j, 0 ≤ inner ℝ (u i) (z j-z i))
    (he : ∀ i, inner ℝ (u i) (z (σ i)-z i) = 0) :
    ∑ i, angle (u i) (u (σ i)) ≤ 2*Real.pi := by
  have hm (i : ι) (t : ℝ) : t • u i ≠ u (σ i) :=
    (LinearIndependent.pair_iff' (show u i ≠ 0 by intro h; simpa [h] using hu i)).mp (hli i) t
  apply sum_angle_le_two_pi_of_disjoint_positivePairSectors u (u ∘ σ) hu (fun i => hu (σ i)) hli
  · intro i
    have hn : u i ≠ -u (σ i) := by
      intro h
      exact hm i (-1) (by simp [h])
    have h := (inner_lt_one_iff_real_of_norm_eq_one (hu i) (norm_neg _ |>.trans (hu (σ i)))).mpr hn
    rw [inner_neg_right] at h
    change -1 < inner ℝ (u i) (u (σ i))
    linarith only [h]
  · intro i
    exact (inner_lt_one_iff_real_of_norm_eq_one (hu i) (hu (σ i))).mpr
      (fun h => hm i 1 (by simpa using h))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    have h₁ := strict_corner_support σ z u hinj hli hs he (σ.injective.ne hij.symm) hi
    have h₂ := strict_corner_support σ z u hinj hli hs he (σ.injective.ne hij) hj
    rw [inner_sub_right] at h₁ h₂
    linarith only [h₁,h₂]

private theorem sum_edge_angles_cancel (σ : Equiv.Perm ι) (v d : ι → E)
    (he : ∀ i, v (σ i) ∈ sphericalSegment (v i) (d i)) :
    (∑ i, angle (v i) (v (σ i))) + (∑ i, angle (v (σ i)) (d i)) =
      ∑ i, angle (v (σ i)) (d (σ i)) := by
  rw [← Finset.sum_add_distrib, Equiv.sum_comp σ (fun i => angle (v i) (d i))]
  exact Finset.sum_congr rfl fun i _ => angle_add_angle_eq_of_mem_sphericalSegment (he i)

theorem sum_edge_angles_le_horizon_turns (σ : Equiv.Perm ι) (v d : ι → E)
    (he : ∀ i, v (σ i) ∈ sphericalSegment (v i) (d i)) :
    ∑ i, angle (v i) (v (σ i)) ≤ ∑ i, angle (d i) (d (σ i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    angle_le_angle_add_angle (v (σ i)) (d i) (d (σ i))
  rw [Finset.sum_add_distrib, ← sum_edge_angles_cancel σ v d he] at h
  linarith only [h]

theorem sum_edge_angles_lt_horizon_turns [Nonempty ι] (σ : Equiv.Perm ι) (v d : ι → E)
    (he : ∀ i, v (σ i) ∈ sphericalSegment (v i) (d i))
    (ht : ∀ i, angle (v (σ i)) (d (σ i)) < angle (v (σ i)) (d i) + angle (d i) (d (σ i))) :
    ∑ i, angle (v i) (v (σ i)) < ∑ i, angle (d i) (d (σ i)) := by
  have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ht i
  rw [Finset.sum_add_distrib, ← sum_edge_angles_cancel σ v d he] at h
  linarith only [h]

end LinePackings
