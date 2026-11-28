module

public import LinePackings.Certificates.Map.CoverSound
public import LinePackings.Certificates.Cases.Order10.Perimeter
public import LinePackings.Certificates.Cases.Order10.Isolated
public import LinePackings.Certificates.Cases.Order10.Stress
public import LinePackings.Certificates.Cases.Order10.Orientation
public import LinePackings.Certificates.Cases.Order10.Support
public import LinePackings.Certificates.Cases.Order10.Angles
public import LinePackings.Certificates.Cases.Order10.Gram
public import LinePackings.Certificates.Cases.Order10.GramVectors
public import LinePackings.Certificates.Cases.Order10.GramOrient
public import LinePackings.Certificates.Cases.Order10.Room
public import LinePackings.Certificates.Cases.Order10.NoPlace
public import LinePackings.Certificates.Cases.Order10.GramPair
public import LinePackings.Certificates.Cases.Order10.Near10
public import LinePackings.Certificates.Cases.Order10.Motion
public import LinePackings.Certificates.Direct.Order10.Witnesses
public import LinePackings.Certificates.Direct.Order10Faces

/-! # Coverage of all 13,473 source maps for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map
open LinePackings.Census.PackedDisk

noncomputable def subgraphIdx10 : List Nat := (List.range ntab10).filter fun i => LinePackings.DirectSubgraphs.covered LinePackings.DirectSubgraphs.Order10.batches i

noncomputable def faceCaseIdx10 : List Nat := LinePackings.DirectSubgraphs.Order10Faces.indices

noncomputable def lists10 : List (List Nat) :=
  [perimIdx10, isoIdx10, stressIdx10, orientIdx10, supportIdx10, angleIdx10, gramIdx10, gramvIdx10, gramoIdx10, roomIdx10, noplaceIdx10, grampIdx10, near10Idx10, motionIdx10, subgraphIdx10, faceCaseIdx10]

theorem cover10 : Covers ntab10 lists10 := coverB_sound (by decide +kernel)

end LinePackings.Certificates.Map
