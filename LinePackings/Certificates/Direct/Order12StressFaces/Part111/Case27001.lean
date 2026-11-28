module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27001

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27001Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdijk,blg,cfJK,cKL,dLje,eiG,eGH,fHI",12,0xa1000284012100014000410400444145,[0x4628405,0xd0bb8806,0x8c03,0x1c613,0x35b4a15,0xafb44e16,0x20c23,0x1567d1026,0x1d233,0x13575d636,0x755844,0x6d1e54,0x22063,0x45273,0x4a083,0xa36484,0x46693,0x9b2a94,0xc9c6ca5,0x17849ab5]⟩

def row27001Orientation : OrientationData 12 := .signed 0x3100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,15,8,20,2⟩,⟨7,11,20,15,2⟩,⟨7,5,15,22,1⟩,⟨18,16,17,19,9⟩,⟨18,17,19,12,9⟩,⟨10,9,21,14,3⟩,⟨1,19,23,16,0⟩,⟨1,12,16,6,0⟩,⟨15,14,8,18,13⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨9,8,9,3,7⟩]

def row27001Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [2, 6, 16, 18, 20], 3⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .fan ⟨8,2,6,16⟩,
    .fan ⟨16,18,8,6⟩]

def tree27001 : CoherenceTree 12 := .box (.close 8 0x93213210219332912130321091842130)

set_option maxHeartbeats 2000000 in
theorem tree27001_checked : tree27001.withAngles (PackedGram.pattern row27001Code.edges)
    (row27001Orientation : OrientationData 12).signs row27001Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27001 : FaceCase 12 Order12.bounds tab12 where
  index := 27001
  code := row27001Code
  orientation := row27001Orientation
  cuts := row27001Cuts
  tree := tree27001
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27001_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
