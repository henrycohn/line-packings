module

public import LinePackings.Geometry.Spherical.SphericalSectorCaps
public import LinePackings.Geometry.Circles.CircleAngularMetric
public import LinePackings.Geometry.NonnegativeRays
public import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # Exact angular measure of finite disjoint plane sectors

The canonical period-`2π` clock pulls each strict short sector back to a
metric ball. Its Haar measure is precisely the angle between the endpoint
rays, so pairwise disjoint sectors have total angle at most `2π`.
-/

public section

namespace LinePackings

open InnerProductGeometry MeasureTheory

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

local instance : NullSingletonClass (volume : Measure (AddCircle (2 * Real.pi))) where
  measure_singleton θ := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp only [mul_zero, min_eq_right Real.two_pi_pos.le, ENNReal.ofReal_zero]

theorem exists_positivePairSector_clock_ball {p q : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hli : LinearIndependent ℝ ![p, q])
    (hlo : -1 < inner ℝ p q) (hhi : inner ℝ p q < 1) :
    ∃ φ : AddCircle (2 * Real.pi),
      {θ : AddCircle (2 * Real.pi) | (AddCircle.toCircle θ : ℂ) ∈ positivePairSector p q} =
        Metric.ball φ (angle p q / 2) := by
  let m : Circle := ⟨NormedSpace.normalize (p + q), by
    change NormedSpace.normalize (p + q) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact (normalized_add_angle_halves hp hq hlo).1⟩
  let φ := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm m
  have hφ : AddCircle.toCircle φ = m :=
    (AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne' φ).symm.trans
      ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').apply_symm_apply m)
  refine ⟨φ, ?_⟩
  ext θ
  rw [Set.mem_ofPred_eq, Metric.mem_ball,
    mem_positivePairSector_iff_angle_midpoint_lt Complex.finrank_real_complex
      hp hq (AddCircle.toCircle θ).norm_coe hli hlo hhi]
  change angle (m : ℂ) (AddCircle.toCircle θ : ℂ) < angle p q / 2 ↔ _
  rw [← hφ, angle_addCircle_toCircle_eq_dist, dist_comm]

theorem volume_clock_positivePairSector {p q : ℂ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hli : LinearIndependent ℝ ![p, q])
    (hlo : -1 < inner ℝ p q) (hhi : inner ℝ p q < 1) :
    volume {θ : AddCircle (2 * Real.pi) |
      (AddCircle.toCircle θ : ℂ) ∈ positivePairSector p q} = ENNReal.ofReal (angle p q) := by
  obtain ⟨φ, hball⟩ := exists_positivePairSector_clock_ball hp hq hli hlo hhi
  rw [hball, ← measure_congr (AddCircle.closedBall_ae_eq_ball), AddCircle.volume_closedBall]
  rw [mul_div_cancel₀ _ two_ne_zero, min_eq_right]
  exact (angle_le_pi p q).trans (by linarith only [Real.pi_pos])

theorem sum_angle_le_two_pi_of_disjoint_positivePairSectors
    {ι : Type*} [Fintype ι] (p q : ι → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hli : ∀ i, LinearIndependent ℝ ![p i, q i])
    (hlo : ∀ i, -1 < inner ℝ (p i) (q i)) (hhi : ∀ i, inner ℝ (p i) (q i) < 1)
    (hdis : Pairwise fun i j => Disjoint (positivePairSector (p i) (q i))
      (positivePairSector (p j) (q j))) :
    ∑ i, angle (p i) (q i) ≤ 2 * Real.pi := by
  classical
  let S (i : ι) : Set (AddCircle (2 * Real.pi)) :=
    {θ | (AddCircle.toCircle θ : ℂ) ∈ positivePairSector (p i) (q i)}
  have hmeas (i : ι) : MeasurableSet (S i) := by
    obtain ⟨φ, hball⟩ := exists_positivePairSector_clock_ball (hp i) (hq i) (hli i) (hlo i) (hhi i)
    rw [show S i = _ from hball]
    exact measurableSet_ball
  have hdis' : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    exact (hdis hij).preimage (fun θ : AddCircle (2 * Real.pi) => (AddCircle.toCircle θ : ℂ))
  have hsum := sum_measure_le_measure_univ (μ := volume) (s := Finset.univ)
    (fun i _ => (hmeas i).nullMeasurableSet)
    (fun i _ j _ hij => (hdis' hij).aedisjoint)
  simp only [S, volume_clock_positivePairSector (hp _) (hq _) (hli _) (hlo _) (hhi _),
    AddCircle.measure_univ] at hsum
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => angle_nonneg (p i) (q i))] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff Real.two_pi_pos.le).mp hsum

theorem sum_angle_eq_two_pi_of_positivePairSector_partition
    {ι : Type*} [Fintype ι] {K : Set ℂ} (hK : K.Finite)
    (hunit : ∀ z ∈ K, ‖z‖ = 1) (p q : ι → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hli : ∀ i, LinearIndependent ℝ ![p i, q i])
    (hlo : ∀ i, -1 < inner ℝ (p i) (q i)) (hhi : ∀ i, inner ℝ (p i) (q i) < 1)
    (hdis : Pairwise fun i j => Disjoint (positivePairSector (p i) (q i))
      (positivePairSector (p j) (q j)))
    (hcover : (nonnegativeRayUnion K)ᶜ = ⋃ i, positivePairSector (p i) (q i)) :
    ∑ i, angle (p i) (q i) = 2 * Real.pi := by
  classical
  let f (θ : AddCircle (2 * Real.pi)) : ℂ := AddCircle.toCircle θ
  let S (i : ι) : Set (AddCircle (2 * Real.pi)) := f ⁻¹' positivePairSector (p i) (q i)
  have hmeas (i : ι) : MeasurableSet (S i) := by
    obtain ⟨φ, hball⟩ := exists_positivePairSector_clock_ball (hp i) (hq i) (hli i) (hlo i) (hhi i)
    rw [show S i = _ from hball]
    exact measurableSet_ball
  have hdis' : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun _ _ hij => (hdis hij).preimage f
  have hsum : volume (⋃ i, S i) = ENNReal.ofReal (∑ i, angle (p i) (q i)) := by
    rw [measure_iUnion hdis' hmeas, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => angle_nonneg (p i) (q i))]
    exact Finset.sum_congr rfl fun i _ =>
      volume_clock_positivePairSector (hp i) (hq i) (hli i) (hlo i) (hhi i)
  have hfinj : Function.Injective f := by
    intro θ φ h
    exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h)
  have hfinite : (f ⁻¹' K).Finite := Set.Finite.preimage hfinj.injOn hK
  have hsubset : (⋃ i, S i)ᶜ ⊆ f ⁻¹' K := by
    intro θ hθ
    have hnot : f θ ∉ ⋃ i, positivePairSector (p i) (q i) := by
      intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact hθ (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hray : f θ ∈ nonnegativeRayUnion K := by
      by_contra h
      exact hnot (hcover ▸ h)
    have hn : ‖f θ‖ = 1 := (AddCircle.toCircle θ).norm_coe
    have hne : f θ ≠ 0 := (AddCircle.toCircle θ).coe_ne_zero
    have h := (mem_nonnegativeRayUnion_iff_normalize_mem hunit hne).mp hray
    rwa [NormedSpace.normalize_eq_self_of_norm_eq_one hn] at h
  have hnull : volume ((⋃ i, S i)ᶜ) = 0 :=
    measure_mono_null hsubset (hfinite.measure_zero volume)
  have hfull : volume (⋃ i, S i) = volume (Set.univ : Set (AddCircle (2 * Real.pi))) := by
    apply measure_eq_measure_of_null_sdiff (Set.subset_univ _)
    have hdiff : Set.univ \ (⋃ i, S i) = (⋃ i, S i)ᶜ :=
      Set.ext fun θ => and_iff_right (Set.mem_univ θ)
    rw [hdiff]
    exact hnull
  rw [hsum, AddCircle.measure_univ] at hfull
  have hsum_nonneg := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => angle_nonneg (p i) (q i)
  exact le_antisymm
    ((ENNReal.ofReal_le_ofReal_iff Real.two_pi_pos.le).mp hfull.le)
    ((ENNReal.ofReal_le_ofReal_iff hsum_nonneg).mp hfull.ge)

end LinePackings
