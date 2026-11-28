module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 28407

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row28407Code : RotationCode := ⟨"12 bcd,adef,agh,aijeb,bdjk,bkg,cfIJ,cJl,dlG,dGHe,eLf,hKi",12,0x85000001400a140204000410400444145,[0x4628405,0xd0b38806,0x8c03,0x1c613,0x35b4a15,0xafbc4e16,0x20c23,0x551024,0x1d233,0x4d5634,0x74d844,0x6c9e54,0x936064,0x22463,0x4d273,0x8b2674,0x14bbe485,0x1375aa95,0xc8de8a5,0x15b41ab5]⟩

def row28407Orientation : OrientationData 12 := .signed 0x71a0220e2080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004868080000040680800000204008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000133882000001700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨18,5,23,17,1⟩,⟨18,15,17,12,7⟩,⟨10,17,19,14,4⟩,⟨1,19,22,16,0⟩,⟨1,12,16,6,0⟩,⟨6,13,6,8,2⟩,⟨16,11,18,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,14,7,19,9⟩,⟨17,9,9,21,3⟩,⟨3,8,3,7,1⟩]

def row28407Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 1⟩,
    .sector ⟨6, [0, 16, 18, 8, 2], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 1⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 2⟩,
    .sector ⟨6, [16, 18, 8, 2, 0], 3⟩,
    .sector ⟨12, [4, 10, 17, 19], 2⟩,
    .sector ⟨12, [4, 10, 17, 19], 3⟩,
    .sector ⟨18, [6, 13, 15, 8], 2⟩,
    .sector ⟨18, [15, 8, 6, 13], 1⟩,
    .sector ⟨22, [14, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,18⟩]

def tree28407 : CoherenceTree 12 := .split (206743370393976) (.box (.close 29 0x31202197719371327391329192712130732071203210219771947094748271828791928142814230713021307193428390437082703232808230)) (.box (.close 33 0x972121309210321021877182879192717180984081302130321021977194709474827182873284328032703292814281423071302130328771934283873232808230))

set_option maxHeartbeats 2000000 in
theorem tree28407_checked : tree28407.withAngles (PackedGram.pattern row28407Code.edges)
    (row28407Orientation : OrientationData 12).signs row28407Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case28407 : FaceCase 12 Order12.bounds tab12 where
  index := 28407
  code := row28407Code
  orientation := row28407Orientation
  cuts := row28407Cuts
  tree := tree28407
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree28407_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
