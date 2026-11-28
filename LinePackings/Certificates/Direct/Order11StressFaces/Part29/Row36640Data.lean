module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Geometry.Gram.RankThreeAngleSplitChecks

/-! # Rotation data for ordered-face row 36640

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def row36640Pattern : ScaledGramReplay.Pattern 11 := PackedGram.pattern 0x850008500014041008401404045

def row36640Orientation : OrientationData 11 := .signed 0x9c2ab2b372c000002ab9ac0000000000000000000000000001d0aac6d60e6155adac10e0d0aac00000000000000000000017556b000001ab8cb000000000000000016514950dab80000048ca2400000000000000000d55aca288900000000000000000000000000000000000000000000000000000000000000000021372c0000020b9ac0000026682c000000000000000024f6b45cdcb5127b59b8cb000000000000000000000064d4340000000000000000000001549074cb9ac0000044a91c000000000000000024811c0000000000000000000000000000000000000000000000000000000838cb00000000000000000000001b043800000000000000000000000000056682c000000000000000051030c0000044880d02203000000140c320600c00000000001800430000007b50d0ce60873082000000039820000005b8cb000000000000000000000000000000000000001219c2000001019c20000000000000000000000000000628890000000000000000000000000000000004cc2080000058030800000184008000000000000000014811c000000000000000000000122841404504508010000003090310600c00000000001009030000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,13,16,8,0⟩,⟨6,12,8,18,2⟩,⟨6,11,18,10,2⟩,⟨8,14,20,12,4⟩,⟨1,15,12,14,0⟩,⟨10,7,19,11,3⟩,⟨10,9,11,21,5⟩,⟨12,5,13,15,1⟩,⟨11,3,7,17,1⟩,⟨7,4,3,11,1⟩]

def row36640Cuts : List (AngleCut 11) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 8, 10], 1⟩,
    .sector ⟨4, [0, 10, 12], 1⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 14, 16], 1⟩,
    .sector ⟨6, [0, 14, 16], 2⟩,
    .sector ⟨6, [14, 16, 0], 1⟩,
    .sector ⟨8, [2, 16, 13, 18], 1⟩,
    .sector ⟨8, [2, 16, 13, 18], 2⟩,
    .sector ⟨8, [16, 13, 18, 2], 1⟩,
    .sector ⟨8, [16, 13, 18, 2], 2⟩,
    .sector ⟨8, [13, 18, 2, 16], 1⟩,
    .sector ⟨10, [2, 18, 20, 4], 1⟩,
    .sector ⟨10, [2, 18, 20, 4], 2⟩,
    .sector ⟨10, [2, 18, 20, 4], 3⟩,
    .sector ⟨10, [18, 20, 4, 2], 1⟩,
    .sector ⟨10, [18, 20, 4, 2], 2⟩,
    .sector ⟨12, [4, 20, 9, 14], 1⟩,
    .sector ⟨12, [4, 20, 9, 14], 2⟩,
    .sector ⟨12, [4, 20, 9, 14], 3⟩,
    .sector ⟨12, [20, 9, 14, 4], 1⟩,
    .sector ⟨12, [20, 9, 14, 4], 2⟩,
    .sector ⟨12, [9, 14, 4, 20], 1⟩,
    .sector ⟨14, [6, 12, 19], 1⟩,
    .sector ⟨14, [6, 12, 19], 2⟩,
    .sector ⟨16, [6, 21, 8], 1⟩,
    .sector ⟨16, [6, 21, 8], 2⟩,
    .sector ⟨18, [8, 15, 10], 2⟩,
    .sector ⟨18, [15, 10, 8], 1⟩,
    .sector ⟨20, [10, 17, 12], 1⟩]

end LinePackings.DirectSubgraphs.Order11StressFaces
