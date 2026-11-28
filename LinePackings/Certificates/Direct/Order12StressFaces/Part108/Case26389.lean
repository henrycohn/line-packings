module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26389

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26389Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bkHl,clEJ,cKFi,dhL,eGk,fjH,fIg",12,0x85001210002100404020408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xeacd845,0xd951e55,0x86de065,0x11b31275,0x49a83,0x32693,0xb45ea4,0x3e8a3,0x55cb3,0x742eb4]⟩

def row26389Orientation : OrientationData 12 := .signed 0x5118118a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,13,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,11,18,20,2⟩,⟨7,17,20,10,2⟩,⟨16,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨10,9,19,21,3⟩,⟨10,18,21,14,4⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩]

def row26389Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨2, [8, 10, 0, 6], 1⟩,
    .sector ⟨4, [12, 14, 0], 1⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨10, [2, 20, 15, 22], 2⟩,
    .sector ⟨12, [4, 22, 9, 19], 2⟩,
    .sector ⟨14, [4, 21, 11, 16], 2⟩,
    .sector ⟨22, [10, 17, 12], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26389 : CoherenceTree 12 := .split (206743370393976) (.box (.close 9 0x324032103241214021303210426532545462)) (.box (.close 7 0x3120324032412140426521656571))

set_option maxHeartbeats 2000000 in
theorem tree26389_checked : tree26389.withAngles (PackedGram.pattern row26389Code.edges)
    (row26389Orientation : OrientationData 12).signs row26389Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26389 : FaceCase 12 Order12.bounds tab12 where
  index := 26389
  code := row26389Code
  orientation := row26389Orientation
  cuts := row26389Cuts
  tree := tree26389
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
