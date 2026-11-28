module

public import LinePackings.Geometry.Spherical.AntipodalCycleEmbeddings
public import LinePackings.Geometry.Spherical.AntipodalCircleProjection

/-! # The same marked contact curve upstairs and in the antipodal quotient

Every first-half edge descends with its entire original parameter interval.
Both circle images detect exactly the original first-half line labels.
-/

public section

namespace LinePackings

theorem exists_antipodalCycle_projective_embedding {N : ℕ} (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u))
    (hp : (antipodalDoubleWalk p).IsCycle) :
    ∃ F : AddCircle ((2*p.length : ℕ) : ℝ) → UnitSphere (Space 3),
      Topology.IsClosedEmbedding F ∧
      (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam P (antipodalCycleDart P p i) t) ∧
      Set.range F = contactWalkArcUnion P (antipodalDoubleWalk p) ∧
      (∀ z, F (z+((p.length : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ))) =
        unitSphereAntipode (F z)) ∧
      (∀ i : Fin (2*p.length), F ((i.val : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ)) =
        liftedSpherePoint P ((antipodalDoubleWalk p).getVert i.val)) ∧
      (∀ v, liftedSpherePoint P v ∈ Set.range F ↔
        ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) ∧
    ∃ G : AddCircle (p.length : ℝ) → SphereAntipodalQuotient (Space 3),
      Topology.IsClosedEmbedding G ∧
      (∀ x : ℝ, G (x : AddCircle (p.length : ℝ)) =
        sphereAntipodalMk (F (x : AddCircle ((2*p.length : ℕ) : ℝ)))) ∧
      (∀ i t, G (cyclicIntervalPoint i t) =
        sphereAntipodalMk (contactArcParam P (contactWalkDart P p i) t)) ∧
      Set.range G = sphereAntipodalMk '' contactWalkArcUnion P (antipodalDoubleWalk p) ∧
      (∀ i : Fin p.length, G ((i.val : ℝ) : AddCircle (p.length : ℝ)) =
        sphereAntipodalMk (liftedSpherePoint P (p.getVert i.val))) ∧
      (∀ v, sphereAntipodalMk (liftedSpherePoint P v) ∈ Set.range G ↔
        ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) := by
  obtain ⟨F,hF,hmark,hrange,hhalf,hvertex,hlabels⟩ := exists_antipodalCycle_embedding P p hp
  have hk : 0 < p.length := by
    have hn := hp.three_le_length
    rw [antipodalDoubleWalk_length] at hn
    omega
  obtain ⟨G,hG,hreal,hGrange⟩ := exists_antipodal_circle_projection hk F hF hhalf
  have hGmark (i : Fin p.length) (t : unitInterval) :
      G (cyclicIntervalPoint i t) = sphereAntipodalMk (contactArcParam P (contactWalkDart P p i) t) := by
    rw [cyclicIntervalPoint,hreal]
    change sphereAntipodalMk (F (cyclicIntervalPoint (⟨i.val,by omega⟩ : Fin (2*p.length)) t)) = _
    rw [hmark,antipodalCycleDart_first]
  refine ⟨F,hF,hmark,hrange,hhalf,hvertex,hlabels,G,hG,hreal,hGmark,
    hGrange.trans (congrArg (fun S => sphereAntipodalMk '' S) hrange),?_,?_⟩
  · intro i
    simpa only [cyclicIntervalPoint_zero,contactArcParam_zero,contactWalkDart_fst] using hGmark i 0
  · intro v
    rw [hGrange,← hlabels v]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,heq⟩
      rcases (sphereAntipodalMk_eq_iff _ _).mp heq with h | h
      · exact ⟨z,h⟩
      · exact ⟨z+((p.length : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ)),(hhalf z).trans h⟩
    · rintro ⟨z,hz⟩
      exact ⟨F z,Set.mem_range_self z,congrArg sphereAntipodalMk hz⟩

end LinePackings
