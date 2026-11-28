module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27678

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27678Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfIl,clEK,dKGj,diLe,fHI,gJh",12,0x214000a10010140204008410400404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x759844,0x6dde54,0x4a063,0x46673,0x7de484,0x9d9c94,0x6468a4,0xac1ab4,0xb4e2c4,0x84aed4]⟩

def row27678Orientation : OrientationData 12 := .signed 0x3100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,15,2⟩,⟨7,5,15,20,1⟩,⟨16,18,17,12,10⟩,⟨10,15,22,14,4⟩,⟨1,9,14,21,0⟩,⟨1,17,21,16,0⟩,⟨1,12,16,6,0⟩,⟨14,19,18,23,8⟩,⟨14,11,23,15,5⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨5,4,5,1,3⟩,⟨15,8,19,9,3⟩]

def row27678Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨12, [4, 10, 17, 22], 1⟩,
    .sector ⟨12, [4, 10, 17, 22], 2⟩,
    .sector ⟨12, [10, 17, 22, 4], 2⟩,
    .sector ⟨14, [4, 22, 9, 21], 1⟩,
    .sector ⟨14, [4, 22, 9, 21], 2⟩,
    .sector ⟨16, [6, 21, 13, 18], 2⟩,
    .sector ⟨18, [6, 16, 23, 8], 2⟩,
    .sector ⟨18, [16, 23, 8, 6], 2⟩]

def tree27678 : CoherenceTree 12 := .box (.close 5 0x312032b6b25332102184)

set_option maxHeartbeats 2000000 in
theorem tree27678_checked : tree27678.withAngles (PackedGram.pattern row27678Code.edges)
    (row27678Orientation : OrientationData 12).signs row27678Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27678 : FaceCase 12 Order12.bounds tab12 where
  index := 27678
  code := row27678Code
  orientation := row27678Orientation
  cuts := row27678Cuts
  tree := tree27678
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27678_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
