module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29462

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29462Code : RotationCode := ⟨"12 bcd,adef,aghi,ajeb,bdHIf,bekg,cfl,clE,cEK,dKL,fIJ,gJh",12,0x214002810000040021008410410444145,[0x4628405,0xd2ac0806,0x8c03,0x1c613,0x35b4a15,0xb1a4ce16,0x20c23,0x29023,0x1d233,0x25633,0x759844,0x825c44,0x6dde54,0x7a2254,0x87de465,0x13b39275,0x552284,0x855694,0xcb4e8a5,0x1595dab5]⟩

def row29462Orientation : OrientationData 12 := .signed 0x540204000000000000000000000000000000000000000000003100200000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,10,2⟩,⟨18,5,20,19,1⟩,⟨18,15,19,22,7⟩,⟨10,11,14,4,9⟩,⟨1,17,16,21,0⟩,⟨1,19,21,18,0⟩,⟨1,14,18,6,0⟩,⟨16,13,8,17,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,9,3⟩,⟨17,9,9,11,3⟩,⟨19,12,13,23,5⟩]

def row29462Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨8, [6, 15, 17, 10, 2], 1⟩,
    .sector ⟨8, [15, 17, 10, 2, 6], 2⟩,
    .sector ⟨12, [4, 10, 22], 1⟩,
    .sector ⟨14, [4, 22, 9], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,10,2,6⟩]

def tree29462 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x532032755043)) (.box (.close 3 0x532032545043))

set_option maxHeartbeats 2000000 in
theorem tree29462_checked : tree29462.withAngles (PackedGram.pattern row29462Code.edges)
    (row29462Orientation : OrientationData 12).signs row29462Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29462 : FaceCase 12 Order12.bounds tab12 where
  index := 29462
  code := row29462Code
  orientation := row29462Orientation
  cuts := row29462Cuts
  tree := tree29462
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
