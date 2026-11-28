module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 28385

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row28385Code : RotationCode := ⟨"12 bcd,adef,agh,aijeb,bdjk,bHl,clJ,cKFi,dhL,dGke,ejH,fIg",12,0x85001204002140404020400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0xeacd845,0xd951e55,0x126de065,0x22463,0x4d273,0x11b32675,0x52483,0x4ea93,0xb45ea4,0x742eb4]⟩

def row28385Orientation : OrientationData 12 := .signed 0x8eaac13e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122841540204508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,15,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,11,20,15,2⟩,⟨18,5,15,17,1⟩,⟨15,14,7,19,9⟩,⟨10,17,19,21,4⟩,⟨10,9,21,14,3⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨6,13,6,8,2⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨14,8,7,9,3⟩]

def row28385Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨8, [2, 6, 18, 20], 3⟩,
    .sector ⟨10, [2, 15, 22], 1⟩,
    .sector ⟨14, [4, 21, 11, 16], 1⟩,
    .sector ⟨14, [4, 21, 11, 16], 2⟩,
    .sector ⟨14, [21, 11, 16, 4], 1⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨20, [18, 15, 8], 1⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩,
    .fan ⟨18,20,8,6⟩]

def tree28385 : CoherenceTree 12 := .split (206743370393976) (.box (.close 18 0xa0727091a2312130321021a771a3a25397a1a5313210a194a094a1937193a04390432150)) (.box (.close 19 0x10a3a0727091a2312150321021a771a3a25397a1a53150213210a19471a3a193a04390432150))

set_option maxHeartbeats 2000000 in
theorem tree28385_checked : tree28385.withAngles (PackedGram.pattern row28385Code.edges)
    (row28385Orientation : OrientationData 12).signs row28385Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case28385 : FaceCase 12 Order12.bounds tab12 where
  index := 28385
  code := row28385Code
  orientation := row28385Orientation
  cuts := row28385Cuts
  tree := tree28385
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree28385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
