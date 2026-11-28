module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 9465

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row9465Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,ckIEl,dlJ,dKGe,eLHf,fIg,gJh",12,0x214000850008500214001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0x651444,0x5d5a54,0x2155cdc66,0x1f2552276,0x95da84,0x36083,0x45893,0x65a694,0x468c3,0x560d3,0x4ece3,0x5e4f3]⟩

def row9465Orientation : OrientationData 12 := .signed 0x48ca2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc20800000000000000001840080000000000000000000000000000000000000000000000000000000000000000004184700000122041000000408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,18,0⟩,⟨0,11,18,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,13,16,8,2⟩,⟨12,5,13,23,1⟩,⟨12,19,23,18,8⟩,⟨11,7,7,17,3⟩,⟨11,16,17,20,7⟩,⟨1,15,12,22,0⟩,⟨1,18,22,14,0⟩,⟨10,4,19,11,1⟩,⟨10,9,11,21,5⟩,⟨10,17,21,16,6⟩,⟨5,3,1,7,3⟩,⟨7,14,9,17,3⟩]

def row9465Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 13, 18], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 22], 1⟩,
    .sector ⟨12, [4, 20, 17, 9, 22], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 22], 3⟩,
    .sector ⟨16, [6, 21, 13, 8], 2⟩,
    .fan ⟨16,21,13,8⟩]

def tree9465 : CoherenceTree 12 := .split (206743370393976) (.box (.close 10 0x6430431040a840a6a0644082a062603260314021)) (.box (.close 14 0x4280824040a880a4a084a064a0626032403143804310408260314021))

set_option maxHeartbeats 2000000 in
theorem tree9465_checked : tree9465.withAngles (PackedGram.pattern row9465Code.edges)
    (row9465Orientation : OrientationData 12).signs row9465Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case9465 : FaceCase 12 Order12.bounds tab12 where
  index := 9465
  code := row9465Code
  orientation := row9465Orientation
  cuts := row9465Cuts
  tree := tree9465
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9465_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
