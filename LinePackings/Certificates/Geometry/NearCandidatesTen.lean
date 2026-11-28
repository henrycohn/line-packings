module

public import LinePackings.Certificates.Geometry.NearCandidates
public import LinePackings.DimensionThree.Ten.LocalFamily
import LinePackings.DimensionThree.Ten.CoreFrameEnclosures

/-! # Near the fixed nine-vector core of the ten-line family

Any admissible placement of the tenth line is retained, including the boundary
of the parameter region and the pole.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

theorem mem_ten_family_of_near_core {X : Configuration 3 10} {m : ℕ} (hm : m ≤ 10)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ coherence10) {a : List (ℕ × Bool)}
    (hnear : NearCandN m 9 (frameCoords core10Frame) (1/432) (mapCoordinates X) a) :
    ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ) := by
  obtain ⟨Z, hZ, hcore⟩ := exists_congruent_with_isolated_core (by decide : 3 ≤ 9) hm
    (by decide : 9 ≤ 10) (den := 432) TenCoreFrameBounds.pointInterval TenCoreFrameBounds.point_mem
    (by decide +kernel) (by decide +kernel) TenCoreIsolation.framed_isolation hX hc hnear
  obtain ⟨θ, φ, hpar, hfamily⟩ := exists_admissible_of_core_congruent Z (hZ.unit_norm hX)
    (hZ.coherence_eq ▸ hc) (hcore.trans congruent_core10Frame.symm)
  exact ⟨θ, φ, hpar, hZ.trans hfamily⟩

/-- Eliminate the ten-line `GramNear` case of the finite map classification. -/
theorem mem_ten_family_of_gramNear {P : GPar} {t : ℕ}
    (rule : GramNear P t 9 (frameCoords core10Frame) (1/432))
    {X : Configuration 3 10} (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ coherence10)
    (hm : nv t ≤ 10) {reverse : Bool} (horient : Realizes true t (orientRows reverse (mapCoordinates X)))
    (hgram : GramSat P t (coherence X) (fun i j => dot3 (mapCoordinates X i) (mapCoordinates X j))) :
    ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ) := by
  obtain ⟨a, ha⟩ := near_assignment_of_gramNear rule hX hm horient hgram
  exact mem_ten_family_of_near_core hm hX hc ha

end LinePackings.Certificates
