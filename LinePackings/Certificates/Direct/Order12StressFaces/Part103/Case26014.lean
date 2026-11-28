module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26014

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26014Code : RotationCode := ⟨"12 bcd,adef,agh,ahijb,bjGk,bkl,clE,cid,dhKL,dLe,eIf,fIJg",12,0x285000814000140404001408400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d0aa5846,0x1a8a45e56,0x41c63,0x95e064,0x3e273,0x8da674,0x6de484,0x9d9894,0xb468a4,0xac2eb4]⟩

def row26014Orientation : OrientationData 12 := .signed 0x48e82c00000000000000000000000000020c22c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,17,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,20,2⟩,⟨18,15,17,22,7⟩,⟨17,8,19,9,3⟩,⟨10,9,9,21,3⟩,⟨10,19,21,16,4⟩,⟨10,12,16,14,4⟩,⟨6,13,6,18,2⟩,⟨6,16,18,8,2⟩,⟨11,5,5,15,1⟩,⟨11,14,15,17,5⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩]

def row26014Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 13, 20], 2⟩,
    .sector ⟨10, [2, 20, 22], 2⟩,
    .sector ⟨14, [4, 16, 6], 1⟩,
    .sector ⟨22, [17, 19, 12, 10], 2⟩]

def tree26014 : CoherenceTree 12 := .box (.close 7 0x761076826072706286b176816081)

set_option maxHeartbeats 2000000 in
theorem tree26014_checked : tree26014.withAngles (PackedGram.pattern row26014Code.edges)
    (row26014Orientation : OrientationData 12).signs row26014Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26014 : FaceCase 12 Order12.bounds tab12 where
  index := 26014
  code := row26014Code
  orientation := row26014Orientation
  cuts := row26014Cuts
  tree := tree26014
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26014_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
