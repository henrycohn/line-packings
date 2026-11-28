module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30249

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30249Code : RotationCode := ⟨"12 bcd,aef,afg,aghi,bjk,bkHIc,cld,dKFi,dhFj,eiL,eLHf,gJK",12,0xa04000214010100484021001401404045,[0x228404,0x330804,0x48940c06,0xf19a4616,0x1aca14,0x2b4e14,0x551024,0x4d5634,0x1969c5446,0x17095da56,0xead9865,0x41c63,0xdbd1e75,0x3e273,0xa5e484,0x9daa94,0x45ea3,0x3e8a3,0x55cb3,0x3a0b3]⟩

def row30249Orientation : OrientationData 12 := .signed 0x8bd510000000000000000000000000000645490000000000022462400000000000000000000018a88900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,9,16,18,0⟩,⟨2,14,18,8,0⟩,⟨6,17,20,10,2⟩,⟨8,16,10,17,4⟩,⟨8,3,17,19,1⟩,⟨8,15,19,22,4⟩,⟨8,10,22,12,4⟩,⟨11,19,14,16,6⟩,⟨9,5,5,13,1⟩,⟨9,12,13,23,5⟩,⟨9,4,11,5,1⟩,⟨16,13,15,17,7⟩,⟨3,7,3,9,1⟩,⟨10,18,21,14,6⟩]

def row30249Cuts : List (AngleCut 12) := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 12, 14, 16], 3⟩,
    .sector ⟨6, [12, 14, 16, 0], 2⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 1⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 2⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 3⟩,
    .sector ⟨10, [2, 20, 15, 17, 4], 4⟩,
    .sector ⟨10, [20, 15, 17, 4, 2], 3⟩,
    .sector ⟨10, [15, 17, 4, 2, 20], 2⟩,
    .sector ⟨10, [17, 4, 2, 20, 15], 1⟩,
    .fan ⟨14,21,11,16⟩]

def tree30249 : CoherenceTree 12 := .box (.close 12 0x807272818271807170212170712021a8a285728582656582)

set_option maxHeartbeats 2000000 in
theorem tree30249_checked : tree30249.withAngles (PackedGram.pattern row30249Code.edges)
    (row30249Orientation : OrientationData 12).signs row30249Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30249 : FaceCase 12 Order12.bounds tab12 where
  index := 30249
  code := row30249Code
  orientation := row30249Orientation
  cuts := row30249Cuts
  tree := tree30249
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
