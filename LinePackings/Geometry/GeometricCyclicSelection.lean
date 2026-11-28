module

public import LinePackings.Geometry.Topology.CyclicSelection
public import LinePackings.Geometry.Spherical.AntipodalCycleProjection

/-! # Marked geometric cycles for the same compact-family selection

All original selector conclusions are retained. The same globally shortest
walk produces both standard-circle embeddings, their full edge parameters,
the half-turn, the projection diagram, and every original line label.
No separation or complementary-disk premise is added.
-/

public section

namespace LinePackings

theorem exists_geometric_cyclic_contact_configuration {N : ℕ} (hN : 3 < N)
    {cap : ℝ} (hcap : cap < 1) (C : Set (Configuration 3 N)) (hC : IsCompact C)
    (hopen : IsOpen ((Subtype.val :
      {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration 3 N) ⁻¹' C))
    (hne : ({X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} \ C).Nonempty) :
    ∃ X : Configuration 3 N, ∃ hX : IsLinePacking X,
      coherence X ≤ cap ∧ X ∉ C ∧
      IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 N, (∀ i, ‖Y i‖ = 1) → Y ∉ C →
        coherence Y ≤ coherence X →
          ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        3 ≤ p.length ∧ p.length ≤ N ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle ∧
        Function.Injective (fun i : Fin p.length => (p.getVert i.val).1) ∧
        ∃ F : AddCircle ((2*p.length : ℕ) : ℝ) → UnitSphere (Space 3),
          Topology.IsClosedEmbedding F ∧
          (∀ i t, F (cyclicIntervalPoint i t) = contactArcParam ⟨X,hX⟩ (antipodalCycleDart ⟨X,hX⟩ p i) t) ∧
          Set.range F = contactWalkArcUnion ⟨X,hX⟩ (antipodalDoubleWalk p) ∧
          (∀ z, F (z+((p.length : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ))) =
            unitSphereAntipode (F z)) ∧
          (∀ i : Fin (2*p.length), F ((i.val : ℝ) : AddCircle ((2*p.length : ℕ) : ℝ)) =
            liftedSpherePoint ⟨X,hX⟩ ((antipodalDoubleWalk p).getVert i.val)) ∧
          (∀ v, liftedSpherePoint ⟨X,hX⟩ v ∈ Set.range F ↔
            ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) ∧
        ∃ G : AddCircle (p.length : ℝ) → SphereAntipodalQuotient (Space 3),
          Topology.IsClosedEmbedding G ∧
          (∀ x : ℝ, G (x : AddCircle (p.length : ℝ)) =
            sphereAntipodalMk (F (x : AddCircle ((2*p.length : ℕ) : ℝ)))) ∧
          (∀ i t, G (cyclicIntervalPoint i t) =
            sphereAntipodalMk (contactArcParam ⟨X,hX⟩ (contactWalkDart ⟨X,hX⟩ p i) t)) ∧
          Set.range G = sphereAntipodalMk '' contactWalkArcUnion ⟨X,hX⟩ (antipodalDoubleWalk p) ∧
          (∀ i : Fin p.length, G ((i.val : ℝ) : AddCircle (p.length : ℝ)) =
            sphereAntipodalMk (liftedSpherePoint ⟨X,hX⟩ (p.getVert i.val))) ∧
          (∀ v, sphereAntipodalMk (liftedSpherePoint ⟨X,hX⟩ v) ∈ Set.range G ↔
            ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) := by
  obtain ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq⟩ :=
    exists_cyclic_contact_configuration hN hcap C hC hopen hne
  exact ⟨X,hX,hbound,hout,hlocal,hstar,hlift,hproj,hminimal,u,p,hmin,hlo,hhi,hp,hq,
    shortest_antipodal_projected_injective p hmin,
    exists_antipodalCycle_projective_embedding ⟨X,hX⟩ p hq⟩

end LinePackings
