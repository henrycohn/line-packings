module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26011

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26011Code : RotationCode := ⟨"12 bcd,adef,agh,ahijb,bjGk,bkl,clE,cKid,dhL,dLe,eHf,fIJg",12,0x285000214000140404001408400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0xeaa5845,0xd451e55,0x41c63,0x95e064,0x3e273,0x8da674,0x6de484,0x9d9894,0x168be8a5,0x15742eb5]⟩

def row26011Orientation : OrientationData 12 := .signed 0x7308b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111814046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,17,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,20,2⟩,⟨18,14,15,17,7⟩,⟨18,15,17,22,7⟩,⟨17,8,19,9,3⟩,⟨10,9,9,21,3⟩,⟨10,19,21,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,18,2⟩,⟨6,16,18,8,2⟩,⟨11,5,5,15,1⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩]

def row26011Cuts : List (AngleCut 12) := [.sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 13, 20], 2⟩,
    .sector ⟨14, [4, 21, 16, 6], 2⟩,
    .sector ⟨22, [17, 19, 12, 10], 2⟩]

def tree26011 : CoherenceTree 12 := .box (.close 8 0x80728062706276816081826160212180)

set_option maxHeartbeats 2000000 in
theorem tree26011_checked : tree26011.withAngles (PackedGram.pattern row26011Code.edges)
    (row26011Orientation : OrientationData 12).signs row26011Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26011 : FaceCase 12 Order12.bounds tab12 where
  index := 26011
  code := row26011Code
  orientation := row26011Orientation
  cuts := row26011Cuts
  tree := tree26011
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26011_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
