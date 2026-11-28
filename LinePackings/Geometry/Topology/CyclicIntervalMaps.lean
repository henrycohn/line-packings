module

public import LinePackings.Geometry.Topology.CyclicIntervalParameters
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-! # Continuous descent from complete cyclic edge intervals to a standard circle -/

public section

namespace LinePackings

theorem isQuotientMap_cyclicIntervalPoint {n : ℕ} (hn : 0 < n) :
    Topology.IsQuotientMap (fun p : Σ _ : Fin n, unitInterval => cyclicIntervalPoint p.1 p.2) := by
  let : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  apply Topology.IsQuotientMap.of_surjective_continuous (cyclicIntervalPoint_surjective hn)
  exact continuous_sigma (fun i => continuous_cyclicIntervalPoint i)

theorem existsUnique_continuous_cyclicInterval_lift {n : ℕ} (hn : 0 < n)
    {Y : Type*} [TopologicalSpace Y]
    (E : (Σ _ : Fin n, unitInterval) → Y) (hE : Continuous E)
    (hseam : ∀ i, E ⟨i,1⟩ = E ⟨finRotate n i,0⟩) :
    ∃! F : AddCircle (n : ℝ) → Y,
      Continuous F ∧ ∀ i t, F (cyclicIntervalPoint i t) = E ⟨i,t⟩ := by
  let f : C((Σ _ : Fin n, unitInterval),AddCircle (n : ℝ)) :=
    ⟨fun p => cyclicIntervalPoint p.1 p.2,continuous_sigma (fun i => continuous_cyclicIntervalPoint i)⟩
  let g : C((Σ _ : Fin n, unitInterval),Y) := ⟨E,hE⟩
  have hf : Topology.IsQuotientMap f := isQuotientMap_cyclicIntervalPoint hn
  have hfac : Function.FactorsThrough g f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    rcases (cyclicIntervalPoint_eq_iff i j s t).mp h with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · rfl
    · exact hseam i
    · exact (hseam j).symm
  let F := hf.lift g hfac
  have hmark (i : Fin n) (t : unitInterval) : F (cyclicIntervalPoint i t) = E ⟨i,t⟩ :=
    congrArg (fun k : C((Σ _ : Fin n, unitInterval),Y) => k ⟨i,t⟩) (hf.lift_comp g hfac)
  refine ⟨F,⟨F.continuous,hmark⟩,?_⟩
  intro F' hF'
  funext x
  obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn x
  exact (hF'.2 i t).trans (hmark i t).symm

theorem range_of_cyclicInterval_values {n : ℕ} (hn : 0 < n) {Y : Type*}
    (E : (Σ _ : Fin n, unitInterval) → Y) (F : AddCircle (n : ℝ) → Y)
    (hF : ∀ i t, F (cyclicIntervalPoint i t) = E ⟨i,t⟩) :
    Set.range F = ⋃ i, Set.range (fun t : unitInterval => E ⟨i,t⟩) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective hn x
    exact Set.mem_iUnion.mpr ⟨i,t,(hF i t).symm⟩
  · intro h
    obtain ⟨i,t,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨cyclicIntervalPoint i t,hF i t⟩

end LinePackings
