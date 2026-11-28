module

public import LinePackings.Geometry.Spherical.AntipodalCycleDarts
public import LinePackings.Geometry.Spherical.AntipodalCycleMarks
public import LinePackings.Geometry.Contact.ContactCyclicArcMaps

/-! # The full equivariant marked circle of the literal doubled walk

The actual simple doubled walk produces the embedding. Rotation by its
half-period acts as the packing antipode at every point, with no reversal
of an edge parameter and with no selection of another path.
-/

public section

namespace LinePackings

theorem iUnion_antipodalCycleDart_arcs {N : ℕ} (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u (liftedAntipode u)) :
    (⋃ i : Fin (2*p.length), sphereContactArc P (antipodalCycleDart P p i)) =
      contactWalkArcUnion P (antipodalDoubleWalk p) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨Fin.cast (antipodalDoubleWalk_length p).symm i,hi⟩
  · intro hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨Fin.cast (antipodalDoubleWalk_length p) i,hi⟩

theorem exists_antipodalCycle_embedding {N : ℕ} (P : LinePacking 3 N)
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
        ∃ j : Fin p.length, (p.getVert j.val).1 = v.1) := by
  have hn : 3 ≤ 2*p.length := by simpa only [antipodalDoubleWalk_length] using hp.three_le_length
  obtain ⟨F,hF,hmark,hrange⟩ := exists_contactCyclicArc_embedding P hn
    (antipodalCycleDart P p) (antipodalCycleDart_snd_finRotate P p)
    (antipodalCycleDart_fst_injective P p hp)
  rw [iUnion_antipodalCycleDart_arcs] at hrange
  refine ⟨F,hF,hmark,hrange,?_,?_,?_⟩
  · intro z
    obtain ⟨⟨i,t⟩,rfl⟩ := cyclicIntervalPoint_surjective (by omega : 0 < 2*p.length) z
    rw [← cyclicIntervalPoint_rotate_pow,hmark,hmark,antipodalCycleDart_half_turn,
      contactArcParam_antipode]
  · intro i
    simpa only [cyclicIntervalPoint_zero,contactArcParam_zero,antipodalCycleDart_fst] using hmark i 0
  · intro v
    rw [hrange]
    exact liftedSpherePoint_mem_antipodalWalkArcUnion_iff P p v

end LinePackings
