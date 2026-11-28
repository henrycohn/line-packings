module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27485

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27485Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjGH,bHk,cklE,cEFi,dhL,dLe,flg,gkIJ",12,0x684000050000140404028408400404145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x95e064,0x8da674,0x6de484,0x9d9894,0x14b45ea5,0xe85eab5,0x5a8c3,0x56ed3]⟩

def row27485Orientation : OrientationData 12 := .signed 0x25141000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540204000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,18,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,15,2⟩,⟨16,5,15,17,1⟩,⟨16,13,17,22,7⟩,⟨18,15,22,12,9⟩,⟨10,9,9,14,3⟩,⟨1,17,14,16,0⟩,⟨1,12,16,6,0⟩,⟨6,14,18,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨13,8,7,19,3⟩,⟨17,19,21,23,11⟩]

def row27485Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 20, 22, 9], 1⟩,
    .sector ⟨12, [20, 22, 9, 4], 2⟩,
    .sector ⟨14, [4, 9, 11, 16], 2⟩,
    .sector ⟨22, [20, 17, 19, 12], 2⟩]

def tree27485 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x40a990a4)) (.box (.close 6 0xa490a94040a990a4a094a052))

set_option maxHeartbeats 2000000 in
theorem tree27485_checked : tree27485.withAngles (PackedGram.pattern row27485Code.edges)
    (row27485Orientation : OrientationData 12).signs row27485Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27485 : FaceCase 12 Order12.bounds tab12 where
  index := 27485
  code := row27485Code
  orientation := row27485Orientation
  cuts := row27485Cuts
  tree := tree27485
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27485_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
