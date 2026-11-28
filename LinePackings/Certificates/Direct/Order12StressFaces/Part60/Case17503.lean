module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 17503

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row17503Code : RotationCode := ⟨"12 bcd,ade,afgh,aijb,bklf,ceg,cfIJ,cKL,dLGj,diGk,ejH,eHI",12,0xa0401204012040204000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x4a063,0x46673,0xb3e884,0xa646c85,0x17835695,0xabae94,0x4e2c3,0x424d3]⟩

def row17503Orientation : OrientationData 12 := .signed 0x406808000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111141000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,15,8,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,18,2⟩,⟨6,11,18,20,2⟩,⟨6,14,20,8,2⟩,⟨15,5,22,17,1⟩,⟨15,18,17,12,8⟩,⟨8,9,12,4,10⟩,⟨1,17,14,23,0⟩,⟨1,16,23,16,0⟩,⟨12,19,16,18,6⟩,⟨11,10,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨5,4,5,1,3⟩,⟨9,7,19,21,3⟩]

def row17503Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 20, 22, 10], 1⟩,
    .sector ⟨8, [2, 20, 22, 10], 2⟩,
    .sector ⟨8, [2, 20, 22, 10], 3⟩,
    .sector ⟨8, [20, 22, 10, 2], 2⟩,
    .sector ⟨8, [22, 10, 2, 20], 1⟩,
    .sector ⟨12, [4, 10, 17, 19], 2⟩,
    .sector ⟨12, [10, 17, 19, 4], 1⟩,
    .sector ⟨12, [10, 17, 19, 4], 2⟩,
    .sector ⟨16, [23, 13, 18, 6], 2⟩,
    .sector ⟨18, [16, 13, 20, 6], 2⟩,
    .fan ⟨18,6,16,13⟩]

def tree17503 : CoherenceTree 12 := .split (206743370393976) (.box (.close 9 0x21655162615221606130213051a861833280)) (.box (.close 9 0x106361522130321051b99163216061306183))

set_option maxHeartbeats 2000000 in
theorem tree17503_checked : tree17503.withAngles (PackedGram.pattern row17503Code.edges)
    (row17503Orientation : OrientationData 12).signs row17503Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case17503 : FaceCase 12 Order12.bounds tab12 where
  index := 17503
  code := row17503Code
  orientation := row17503Orientation
  cuts := row17503Cuts
  tree := tree17503
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17503_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
