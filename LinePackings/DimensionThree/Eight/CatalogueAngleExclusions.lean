module

public import LinePackings.DimensionThree.Eight.AnglePeelingExclusions
public import LinePackings.Census.EightCatalogueData

/-! # The direct angle graph proofs on the catalogue's own labels -/

@[expose] public section

namespace LinePackings

def eightAngleCatalogueIndex (i : Fin 6) : ℕ := (![12,19,49,75,78,82] : Fin 6 → ℕ) i

private theorem angle_catalogue_entries_checked : ∀ (i : Fin 6) (a b : Fin 8),
    (Census.eightCatalogue[eightAngleCatalogueIndex i]?.map (fun e => e.pattern a b)) =
      some (eightAngleContactPattern (eightExcludedAngleIndex i) a b) := by
  decide +kernel

theorem EightPeelingLeaf.catalogue_angle_impossible {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (i : Fin 6) {w : Census.EightCatalogueWitness}
    {entry : Census.EightCatalogueCase} (hentry : Census.eightCatalogue[eightAngleCatalogueIndex i]? = some entry)
    (hmatch : w.Matches entry cycle leaf.state) : False := by
  have heq : entry.pattern = eightAngleContactPattern (eightExcludedAngleIndex i) := by
    funext a b
    have h := angle_catalogue_entries_checked i a b
    rw [hentry] at h
    exact Option.some.inj h
  exact leaf.angle_pattern_impossible i w.permutation w.switches
    (heq ▸ hmatch.2.2.1)

end LinePackings
