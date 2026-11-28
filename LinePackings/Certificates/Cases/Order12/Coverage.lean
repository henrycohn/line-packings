module

public import LinePackings.Certificates.Map.CoverSound
public import LinePackings.Certificates.Cases.Order12.Isolated
public import LinePackings.Certificates.Cases.Order12.Stress
public import LinePackings.Certificates.Cases.Order12.Orientation
public import LinePackings.Certificates.Cases.Order12.Support
public import LinePackings.Certificates.Cases.Order12.Angles
public import LinePackings.Certificates.Cases.Order12.Gram
public import LinePackings.Certificates.Cases.Order12.GramVectors
public import LinePackings.Certificates.Cases.Order12.GramOrient
public import LinePackings.Certificates.Cases.Order12.GramPair
public import LinePackings.Certificates.Cases.Order12.Near12
public import LinePackings.Certificates.Direct.Order12.Witnesses
public import LinePackings.Certificates.Direct.Order12Faces

/-! # Coverage of all 30,861 source maps for 12 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

noncomputable def subgraphIdx12 : List Nat := LinePackings.DirectSubgraphs.Order12.indices

noncomputable def faceCaseIdx12 : List Nat := LinePackings.DirectSubgraphs.Order12Faces.indices

def terminalIdx12 : List Nat := [30852]

noncomputable def lists12 : List (List Nat) :=
  [isoIdx12, stressIdx12, orientIdx12, supportIdx12, angleIdx12, gramIdx12, gramvIdx12, gramoIdx12, grampIdx12, near12Idx12, subgraphIdx12, faceCaseIdx12, terminalIdx12]

theorem cover12 : Covers ntab12 lists12 := coverB_sound (by decide +kernel)

end LinePackings.Certificates.Map
