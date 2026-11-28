module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 23107

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23107Pattern : ScaledGramReplay.Pattern 12 := PackedGram.pattern 0x481000204002140404000410401404145

def row23107Orientation : OrientationData 12 := .signed 0x9356f133631349af66c230000000000000000056693c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341c2000000000000000000000000000000000000000000000000000000017033c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133882000001700c200000071002000000000000cd5bc6288b000000000000000004b08c0000000000000000000000000000000000000000000000000000000000000000000000000000000000122841404504000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,20,2⟩,⟨7,17,20,22,2⟩,⟨7,15,22,10,2⟩,⟨10,11,12,4,9⟩,⟨1,16,14,16,0⟩,⟨1,14,16,6,0⟩,⟨13,5,5,15,1⟩,⟨13,12,13,5,8⟩,⟨15,8,7,19,3⟩,⟨11,9,9,21,3⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row23107Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨4, [10, 12, 14, 0], 2⟩,
    .sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 3⟩,
    .sector ⟨12, [4, 10, 19], 2⟩,
    .sector ⟨12, [10, 19, 4], 1⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨18, [6, 13, 8], 1⟩,
    .sector ⟨18, [13, 8, 6], 1⟩,
    .sector ⟨20, [8, 15, 22], 1⟩,
    .sector ⟨22, [10, 20, 17], 2⟩]

end LinePackings.DirectSubgraphs.Order12StressFaces
