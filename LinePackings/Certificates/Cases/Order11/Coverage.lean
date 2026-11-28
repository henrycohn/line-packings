module

public import LinePackings.Certificates.Map.CoverSound
public import LinePackings.Certificates.Cases.Order11.Perimeter
public import LinePackings.Certificates.Cases.Order11.Isolated
public import LinePackings.Certificates.Cases.Order11.Stress
public import LinePackings.Certificates.Cases.Order11.Orientation
public import LinePackings.Certificates.Cases.Order11.Support
public import LinePackings.Certificates.Cases.Order11.Angles
public import LinePackings.Certificates.Cases.Order11.AnglesFourCycle
public import LinePackings.Certificates.Cases.Order11.Gram
public import LinePackings.Certificates.Cases.Order11.GramFourCycle
public import LinePackings.Certificates.Cases.Order11.GramVectors
public import LinePackings.Certificates.Cases.Order11.GramVectorsFourCycle
public import LinePackings.Certificates.Cases.Order11.GramOrient
public import LinePackings.Certificates.Cases.Order11.GramOrientFourCycle
public import LinePackings.Certificates.Cases.Order11.RoomFourCycle
public import LinePackings.Certificates.Cases.Order11.NoPlaceFourCycle
public import LinePackings.Certificates.Cases.Order11.GramPairFourCycle
public import LinePackings.Certificates.Direct.Order11.Witnesses

/-! # Coverage of all 37,289 source maps for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

noncomputable def subgraphIdx11 : List Nat := LinePackings.DirectSubgraphs.Order11.indices

def terminalIdx11 : List Nat := [37044]

noncomputable def lists11 : List (List Nat) :=
  [perimIdx11, isoIdx11, stressIdx11, orientIdx11, supportIdx11, angleIdx11, anglecIdx11, gramIdx11, gramcIdx11, gramvIdx11, gramvcIdx11, gramoIdx11, gramocIdx11, roomcIdx11, noplacecIdx11, grampcIdx11, subgraphIdx11, terminalIdx11]

theorem cover11 : Covers ntab11 lists11 := coverB_sound (by decide +kernel)

end LinePackings.Certificates.Map
