module

public import LinePackings.Census.FaceHistories
public import LinePackings.Census.SignedGraphMatches
public import LinePackings.DimensionThree.Eight.AngleCertificateData
import Mathlib.Tactic.FinCases

/-! # The archived cycle-four history for original angle case 8 -/

@[expose] public section

namespace LinePackings.Census

/-- One terminal record for `8 bcd,aefg,agEF,aFhe,bdhC,bCDH,bHc,dFGe`. -/
def eightAngleCaseEightLeaf : RawState where
  regions := []
  nextVertex := 12
  faces := [[0,1,2,8], [2,3,4,9], [4,5,10,9], [5,6,7,10],
    [7,0,8,11], [8,2,9,11], [9,10,11], [10,7,11]]
  diskEdges := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),(2,8),(0,8),
    (4,9),(2,9),(5,10),(9,10),(7,10),(8,11),(7,11),(9,11),(10,11)]
  edges := [⟨0,1,false⟩,⟨1,2,false⟩,⟨2,3,false⟩,⟨0,3,true⟩,
    ⟨2,4,false⟩,⟨0,4,false⟩,⟨0,5,true⟩,⟨2,5,false⟩,⟨1,6,true⟩,⟨5,6,false⟩,
    ⟨3,6,true⟩,⟨4,7,false⟩,⟨3,7,true⟩,⟨5,7,false⟩,⟨6,7,false⟩]

def eightAngleCaseEightPermutation : Equiv.Perm (Fin 8) :=
  ⟨![1,0,2,6,5,3,4,7], ![1,0,2,5,6,4,3,7], by decide, by decide⟩

def eightAngleCaseEightSwitches : Fin 8 → Bool :=
  ![false,false,false,true,true,true,false,true]

set_option maxRecDepth 10000 in
theorem eight_angle_case_eight_history_checked :
    followFaces ⟨8,5,8⟩ 4 (initial 4) eightAngleCaseEightLeaf.faces =
      some eightAngleCaseEightLeaf := by
  decide +kernel

theorem eight_angle_case_eight_leaf_reachable :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 4)) (initial 4)
      eightAngleCaseEightLeaf :=
  reachable_of_followFaces eight_angle_case_eight_history_checked

theorem eight_angle_case_eight_leaf_terminal : terminal eightAngleCaseEightLeaf = true := by
  decide

theorem eight_angle_case_eight_leaf_matches :
    SignedGraphMatches eightAngleCaseEightLeaf (eightAngleContactPattern 8)
      eightAngleCaseEightPermutation eightAngleCaseEightSwitches := by
  decide +kernel

end LinePackings.Census
