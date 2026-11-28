module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27698

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27698Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cflh,cglEi,dhK,dKLe,fIJ,gJh",12,0x214002810000140404048410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x1548bd026,0x3cd234,0x12e855636,0x39843,0x35e53,0x956064,0x8d2674,0x7de484,0x9d9c94,0xcb4e8a5,0x1595dab5,0x3acc3,0x5ded3]⟩

def row27698Orientation : OrientationData 12 := .signed 0x28812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006281200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨7,5,15,17,1⟩,⟨7,13,17,20,2⟩,⟨16,15,19,22,9⟩,⟨16,18,22,12,10⟩,⟨1,9,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,17,18,23,8⟩,⟨14,19,23,15,8⟩,⟨5,3,1,7,3⟩,⟨5,11,15,5,1⟩,⟨5,4,5,1,3⟩,⟨13,8,7,19,3⟩]

def row27698Cuts : List (AngleCut 12) := [.sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨10, [2, 20, 12], 1⟩,
    .sector ⟨14, [9, 16, 4, 12, 22], 1⟩,
    .sector ⟨18, [21, 23, 8, 6], 2⟩]

def tree27698 : CoherenceTree 12 := .box (.close 1 0xa841)

set_option maxHeartbeats 2000000 in
theorem tree27698_checked : tree27698.withAngles (PackedGram.pattern row27698Code.edges)
    (row27698Orientation : OrientationData 12).signs row27698Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27698 : FaceCase 12 Order12.bounds tab12 where
  index := 27698
  code := row27698Code
  orientation := row27698Orientation
  cuts := row27698Cuts
  tree := tree27698
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27698_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
