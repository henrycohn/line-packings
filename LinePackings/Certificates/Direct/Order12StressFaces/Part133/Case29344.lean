module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29344

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29344Code : RotationCode := ⟨"12 bcd,adef,aghi,aijkb,bkH,blg,cfJK,cEL,cLd,dLG,dGe,fHIJ",12,0x2a1000085002040005008410400404145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x450c24,0xab3d025,0x3d5234,0x975d635,0xe4d5845,0x85dc44,0xda21e55,0x7da254,0x95e064,0xa36464,0x8da674,0x9b2a74,0x64eca4,0xbc9ab4]⟩

def row29344Orientation : OrientationData 12 := .signed 0x1c9aac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000448a1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,12,8,15,2⟩,⟨7,13,15,22,2⟩,⟨18,16,22,19,7⟩,⟨18,17,19,12,7⟩,⟨10,8,21,9,3⟩,⟨10,9,9,14,3⟩,⟨10,11,14,4,9⟩,⟨1,14,16,6,0⟩,⟨6,15,6,20,2⟩,⟨12,4,13,5,1⟩,⟨13,5,5,17,1⟩,⟨8,3,7,3,1⟩,⟨9,19,11,23,3⟩]

def row29344Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 1⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨6, [20, 2, 0, 16, 18], 1⟩,
    .sector ⟨8, [2, 20, 15], 2⟩,
    .sector ⟨8, [20, 15, 2], 1⟩,
    .sector ⟨22, [15, 17, 19, 10], 2⟩]

def tree29344 : CoherenceTree 12 := .box (.close 6 0xa931917071a4a174a7907190)

set_option maxHeartbeats 2000000 in
theorem tree29344_checked : tree29344.withAngles (PackedGram.pattern row29344Code.edges)
    (row29344Orientation : OrientationData 12).signs row29344Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29344 : FaceCase 12 Order12.bounds tab12 where
  index := 29344
  code := row29344Code
  orientation := row29344Orientation
  cuts := row29344Cuts
  tree := tree29344
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
