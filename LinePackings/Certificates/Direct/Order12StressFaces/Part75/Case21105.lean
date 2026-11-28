module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 21105

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21105Code : RotationCode := ⟨"12 bcd,adef,afgh,aieb,bdGj,bkc,ckIEJ,cJl,dlG,eGH,fLg,hKi",12,0x85000005000a100204000408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x2a977c9027,0x1d233,0x266eb55637,0x651444,0x74d844,0x5d5a54,0x6c9e54,0x436064,0x8b1274,0x49a83,0x32693,0x8de8c4,0xada0d4]⟩

def row21105Orientation : OrientationData 12 := .signed 0x8d1930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c0cf00000000000000000000000000000000000000000000000000000000000000000000000000000406808000002040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,13,18,15,2⟩,⟨7,5,15,23,1⟩,⟨7,18,23,20,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,22,0⟩,⟨1,19,22,16,0⟩,⟨1,14,16,6,0⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,15,7,17,1⟩,⟨5,4,5,1,3⟩,⟨11,17,12,19,4⟩,⟨9,8,9,3,7⟩]

def row21105Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 1⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 19], 1⟩,
    .sector ⟨12, [4, 20, 17, 9, 19], 2⟩,
    .sector ⟨12, [4, 20, 17, 9, 19], 3⟩,
    .sector ⟨12, [20, 17, 9, 19, 4], 1⟩,
    .sector ⟨12, [20, 17, 9, 19, 4], 3⟩,
    .sector ⟨12, [17, 9, 19, 4, 20], 1⟩,
    .sector ⟨12, [17, 9, 19, 4, 20], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree21105 : CoherenceTree 12 := .box (.split 3 0xa38680416310 0 8 (140572954762559) (.split 2 0x32808043 3 10 (-126077263713390) (.close 1 0xa983) (.close 9 0x312032a52153325153212140213032a5a398)) (.close 2 0x84308410))

set_option maxHeartbeats 2000000 in
theorem tree21105_checked : tree21105.withAngles (PackedGram.pattern row21105Code.edges)
    (row21105Orientation : OrientationData 12).signs row21105Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21105 : FaceCase 12 Order12.bounds tab12 where
  index := 21105
  code := row21105Code
  orientation := row21105Orientation
  cuts := row21105Cuts
  tree := tree21105
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
