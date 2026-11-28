module

public import LinePackings.Geometry.CompactCongruenceFamilies
public import LinePackings.DimensionThree.Ten.Construction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Compactness of the entire closed ten-line equality family -/

public section

namespace LinePackings

theorem continuous_rattlerBoundary : Continuous rattlerBoundary := by
  have hden : coherence10+latitude10 ≠ 0 := by
    linarith only [coherence10_bounds.1, latitude10_bounds.1]
  unfold rattlerBoundary
  fun_prop

theorem isClosed_admissibleRattler :
    IsClosed {p : ℝ × ℝ | AdmissibleRattler p.1 p.2} := by
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst (continuous_rattlerBoundary.comp continuous_snd))))

theorem isCompact_admissibleRattler :
    IsCompact {p : ℝ × ℝ | AdmissibleRattler p.1 p.2} := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_admissibleRattler
    (s := Set.Icc (0 : ℝ) (1/6) ×ˢ Set.Icc (0 : ℝ) (Real.pi/6))
  intro p hp
  exact ⟨⟨hp.2.2.1, hp.2.2.2.trans (rattlerBoundary_bounds hp.1 hp.2.1).2.1.le⟩,
    hp.1, hp.2.1⟩

theorem continuous_tenLines : Continuous (fun p : ℝ × ℝ => tenLines p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [tenLines, Fin.snoc_last, polarVector, vector3]
    apply (PiLp.continuous_toLp 2 _).comp
    fun_prop
  | cast i =>
    simp only [tenLines, Fin.snoc_castSucc]
    exact continuous_const

/-- Compactness is of the full family under arbitrary ambient rigid motions and relabellings. -/
theorem isCompact_tenLines_family :
    IsCompact {X : Configuration 3 10 |
      ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)} := by
  let C := (fun p : ℝ × ℝ => tenLines p.1 p.2) '' {p | AdmissibleRattler p.1 p.2}
  have hC : IsCompact C := isCompact_admissibleRattler.image continuous_tenLines
  have hunit : ∀ Y ∈ C, ∀ i, ‖Y i‖ = 1 := by
    rintro Y ⟨p, hp, rfl⟩ i
    exact tenLines_unit p.1 p.2 i
  have heq : {X : Configuration 3 10 | ∃ Y ∈ C, Congruent X Y} =
      {X : Configuration 3 10 | ∃ θ φ : ℝ, AdmissibleRattler θ φ ∧ Congruent X (tenLines θ φ)} := by
    ext X
    constructor
    · rintro ⟨Y, ⟨⟨θ,φ⟩, hp, rfl⟩, hcong⟩
      exact ⟨θ,φ,hp,hcong⟩
    · rintro ⟨θ,φ,hp,hcong⟩
      exact ⟨tenLines θ φ, ⟨(θ,φ),hp,rfl⟩,hcong⟩
  rw [← heq]
  exact isCompact_congruent_family hC hunit

end LinePackings
