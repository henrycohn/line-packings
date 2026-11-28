module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30253

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30253Code : RotationCode := ⟨"12 bcd,aef,afg,aghi,bjk,bkIc,clhd,dglK,dFj,eiL,eLHf,gJKh",12,0xa14000214010100084041001401404045,[0x228404,0x330804,0x48940c06,0xf19a4616,0x1aca14,0x2b4e14,0x551024,0x4d5634,0x1969c5446,0x17095da56,0x39863,0x105d5c65,0x35e73,0xfa2a275,0xa5e484,0x9daa94,0x3acc3,0x5ded3,0x56ce3,0x5e8f3]⟩

def row30253Orientation : OrientationData 12 := .signed 0x44aa1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc32c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628890000000000000000000000000000000004cc20800000406608000001840080000000000000000000000000000000000000000000122841000000508010000000000000000000000000000000000000003100200000020801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,11,6,16,0⟩,⟨2,9,16,18,0⟩,⟨2,14,18,8,0⟩,⟨6,13,20,10,2⟩,⟨8,3,17,19,1⟩,⟨8,15,19,22,4⟩,⟨8,16,22,12,4⟩,⟨1,10,12,6,0⟩,⟨11,18,14,21,6⟩,⟨11,7,21,11,3⟩,⟨9,5,5,13,1⟩,⟨9,17,13,23,5⟩,⟨9,4,11,5,1⟩,⟨14,19,23,20,8⟩,⟨13,12,15,7,10⟩]

def row30253Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [12, 14, 16, 0], 2⟩,
    .sector ⟨10, [2, 20, 17, 4], 1⟩,
    .sector ⟨10, [2, 20, 17, 4], 2⟩,
    .sector ⟨10, [2, 20, 17, 4], 3⟩,
    .sector ⟨10, [20, 17, 4, 2], 1⟩,
    .sector ⟨10, [20, 17, 4, 2], 2⟩,
    .sector ⟨12, [4, 22, 14, 6], 3⟩,
    .sector ⟨14, [6, 12, 22, 21], 3⟩,
    .sector ⟨16, [6, 11, 18], 1⟩,
    .sector ⟨18, [16, 23, 8], 1⟩,
    .fan ⟨14,6,12,22⟩,
    .fan ⟨22,21,14,12⟩]

def tree30253 : CoherenceTree 12 := .box (.close 34 0xb7a0a0b7b0a770b3b0a770b3a051b0a7a186b0a3b06370635062612060a3a051506260a2a051a18650a26152a06361535062603253a632a6a8b365a3a073a3b7a3b6b073)

set_option maxHeartbeats 2000000 in
theorem tree30253_checked : tree30253.withAngles (PackedGram.pattern row30253Code.edges)
    (row30253Orientation : OrientationData 12).signs row30253Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30253 : FaceCase 12 Order12.bounds tab12 where
  index := 30253
  code := row30253Code
  orientation := row30253Orientation
  cuts := row30253Cuts
  tree := tree30253
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
