module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 17481

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row17481Code : RotationCode := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIg,cfJ,cKL,dLFj,diGk,ejH,eHI",12,0xa0401204012040084000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x4a063,0x46673,0xb3e884,0x546c84,0xbc1694,0xabae94,0x64e2a4,0x849ab4]⟩

def row17481Orientation : OrientationData 12 := .signed 0x4184700000122041000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,18,2⟩,⟨6,11,18,20,2⟩,⟨6,14,20,8,2⟩,⟨15,5,22,17,1⟩,⟨15,18,17,10,8⟩,⟨8,9,12,4,10⟩,⟨1,17,14,23,0⟩,⟨1,16,23,16,0⟩,⟨12,19,16,18,6⟩,⟨11,10,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,7,19,21,3⟩]

def row17481Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 0], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22, 10], 1⟩,
    .sector ⟨8, [20, 22, 10, 2], 2⟩,
    .sector ⟨10, [4, 8, 17, 12], 2⟩,
    .sector ⟨10, [8, 17, 12, 4], 2⟩,
    .sector ⟨12, [4, 10, 19], 2⟩,
    .sector ⟨14, [4, 21, 23], 1⟩,
    .sector ⟨14, [4, 21, 23], 2⟩,
    .sector ⟨16, [6, 23, 11, 18], 2⟩,
    .sector ⟨16, [23, 11, 18, 6], 2⟩,
    .sector ⟨18, [6, 16, 13, 20], 2⟩,
    .sector ⟨18, [16, 13, 20, 6], 2⟩,
    .sector ⟨20, [8, 18, 15], 1⟩]

def tree17481 : CoherenceTree 12 := .split (206743370393976) (.box (.close 6 0x312021a8a1822130a2853265)) (.box (.close 14 0x324143212130321021a882a54253a182a281213042b9a28543653265))

set_option maxHeartbeats 2000000 in
theorem tree17481_checked : tree17481.withAngles (PackedGram.pattern row17481Code.edges)
    (row17481Orientation : OrientationData 12).signs row17481Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case17481 : FaceCase 12 Order12.bounds tab12 where
  index := 17481
  code := row17481Code
  orientation := row17481Orientation
  cuts := row17481Cuts
  tree := tree17481
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
