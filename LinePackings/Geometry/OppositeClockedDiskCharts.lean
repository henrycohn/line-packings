module

public import LinePackings.Geometry.Topology.DiskClockTranslations
public import LinePackings.Geometry.Spherical.AntipodalDiskCharts

/-! # Constructing the entire opposite disk with the same original boundary clock

An actual image equality transports the whole first chart. The constructed
radial clock translation corrects the half-turn at every boundary parameter,
while the full closed-disk pointwise formula remains visible.
-/

public section

namespace LinePackings

theorem antipode_image_curve_of_halfturn {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (F : AddCircle p → UnitSphere E) (a : AddCircle p)
    (hhalf : ∀ x, F (x+a) = unitSphereAntipode (F x)) :
    unitSphereAntipode '' Set.range F = Set.range F := by
  ext z
  constructor
  · rintro ⟨x,⟨r,rfl⟩,rfl⟩
    exact ⟨r+a,hhalf r⟩
  · rintro ⟨r,rfl⟩
    refine ⟨F (r-a),Set.mem_range_self _,?_⟩
    have h := hhalf (r-a)
    rw [sub_add_cancel] at h
    exact h.symm

theorem exists_opposite_clocked_disk_chart {X : Type*} [TopologicalSpace X]
    (p : ℝ) (hp : p ≠ 0) (a : AddCircle p) (A : X ≃ₜ X)
    (C₁ C₂ : Set X) (himage : A '' C₁ = C₂) (F : AddCircle p → X)
    (hhalf : ∀ r, F (r+a) = A (F r))
    (H₁ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₁)
    (hH₁ : ∀ r, (H₁ (standardDiskBoundaryPoint p hp r)).val = F r) :
    ∃ K : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∀ r, K (standardDiskBoundaryPoint p hp r) = standardDiskBoundaryPoint p hp (r-a)) ∧
      (∀ z, ‖(K z).val‖ = ‖z.val‖) ∧
      K '' {z | ‖z.val‖ < 1} = {z | ‖z.val‖ < 1} ∧
      K '' {z | ‖z.val‖ = 1} = {z | ‖z.val‖ = 1} ∧
    ∃ H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₂,
      (∀ z, (H₂ z).val = A (H₁ (K z)).val) ∧
      ∀ r, (H₂ (standardDiskBoundaryPoint p hp r)).val = F r := by
  obtain ⟨K,hK,hNorm,hOpen,hSphere⟩ := exists_disk_clock_translation p hp a
  let J : C₁ ≃ₜ C₂ :=
    (A.isEmbedding.homeomorphImage C₁).trans (Homeomorph.setCongr himage)
  let H₂ : Metric.closedBall (0 : ℂ) 1 ≃ₜ C₂ := (K.trans H₁).trans J
  have hH₂ (z : Metric.closedBall (0 : ℂ) 1) : (H₂ z).val = A (H₁ (K z)).val := rfl
  refine ⟨K,hK,hNorm,hOpen,hSphere,H₂,hH₂,?_⟩
  intro r
  rw [hH₂,hK,hH₁]
  have h := hhalf (r-a)
  rw [sub_add_cancel] at h
  exact h.symm

end LinePackings
