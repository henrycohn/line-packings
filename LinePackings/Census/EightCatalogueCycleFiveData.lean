module

public import LinePackings.Census.EightCatalogueData

/-! # Witnesses for all cycle-five leaves

-/

@[expose] public section

namespace LinePackings.Census

-- 381 states, 10 leaves, 0 fail the corner weight in the proposal run.
def eightCatalogueCycleFiveProposals : List (List (List ℕ) × EightCatalogueWitness) := [
  ([[0,1,2,3,4,10,11,12],[4,5,6,10],[6,7,11,10],[7,8,12,11],[8,9,0,12]],
    ⟨79, ⟨![0, 1, 4, 7, 2, 5, 3, 6], ![0, 1, 4, 6, 2, 5, 7, 3], by decide, by decide⟩, ![false, false, true, false, false, true, true, false], true⟩),
  ([[0,1,2,3,10,11,12,9],[3,4,5,10],[5,6,11,10],[6,7,12,11],[7,8,9,12]],
    ⟨79, ⟨![0, 1, 5, 4, 2, 6, 3, 7], ![0, 1, 4, 6, 3, 2, 5, 7], by decide, by decide⟩, ![false, false, true, true, false, true, true, false], true⟩),
  ([[0,1,2,10],[2,3,4,5,6,11,12,10],[6,7,8,11],[8,9,12,11],[9,0,10,12]],
    ⟨79, ⟨![0, 1, 5, 4, 6, 2, 7, 3], ![0, 1, 5, 7, 3, 2, 4, 6], by decide, by decide⟩, ![false, false, false, true, true, false, false, true], false⟩),
  ([[0,1,2,10],[2,3,11,10],[3,4,12,11],[4,5,6,12],[6,7,8,9,0,10,11,12]],
    ⟨79, ⟨![0, 4, 1, 5, 3, 7, 2, 6], ![0, 2, 6, 4, 1, 3, 7, 5], by decide, by decide⟩, ![false, true, false, false, true, true, false, false], false⟩),
  ([[0,1,2,10,11,12,8,9],[2,3,4,10],[4,5,11,10],[5,6,12,11],[6,7,8,12]],
    ⟨79, ⟨![0, 1, 6, 4, 2, 7, 5, 3], ![0, 1, 4, 7, 3, 6, 2, 5], by decide, by decide⟩, ![false, false, true, true, false, true, true, true], true⟩),
  ([[0,1,10,9],[1,2,3,4,5,11,12,10],[5,6,7,11],[7,8,12,11],[8,9,10,12]],
    ⟨79, ⟨![0, 4, 1, 6, 3, 5, 2, 7], ![0, 2, 6, 4, 1, 5, 3, 7], by decide, by decide⟩, ![false, true, false, true, true, false, false, true], true⟩),
  ([[0,1,10,9],[1,2,11,10],[2,3,12,11],[3,4,5,12],[5,6,7,8,9,10,11,12]],
    ⟨79, ⟨![0, 1, 4, 7, 2, 5, 3, 6], ![0, 1, 4, 6, 2, 5, 7, 3], by decide, by decide⟩, ![false, false, true, true, false, false, true, true], false⟩),
  ([[0,1,10,11],[1,2,3,10],[3,4,5,6,7,12,11,10],[7,8,9,12],[9,0,11,12]],
    ⟨79, ⟨![0, 1, 6, 4, 2, 5, 7, 3], ![0, 1, 4, 7, 3, 5, 2, 6], by decide, by decide⟩, ![false, false, false, true, false, false, false, true], false⟩),
  ([[0,1,10,11],[1,2,12,10],[2,3,4,12],[4,5,6,7,8,11,10,12],[8,9,0,11]],
    ⟨79, ⟨![0, 1, 6, 4, 2, 5, 3, 7], ![0, 1, 4, 6, 3, 5, 2, 7], by decide, by decide⟩, ![false, false, false, true, false, false, true, true], false⟩),
  ([[0,1,10,11,12,7,8,9],[1,2,3,10],[3,4,11,10],[4,5,12,11],[5,6,7,12]],
    ⟨79, ⟨![0, 1, 7, 4, 5, 2, 6, 3], ![0, 1, 5, 7, 3, 4, 6, 2], by decide, by decide⟩, ![false, false, true, true, false, false, true, true], true⟩),
]

end LinePackings.Census
