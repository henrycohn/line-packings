module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27055

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27055Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdjGk,bkl,cJEK,cKi,dhL,eLG,eGHf,fIJ",12,0x281000294002100404000408400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x755844,0x6d1e54,0x895e065,0x11b4d275,0x51a83,0x36483,0x4d893,0x32a93,0x168be8a5,0x15742eb5]⟩

def row27055Orientation : OrientationData 12 := .signed 0x7308b000000000000000000000000000000000000000000000000000000000000000000000001700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,13,22,19,0⟩,⟨0,16,19,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,20,2⟩,⟨18,11,20,15,5⟩,⟨18,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨16,17,9,12,19⟩,⟨10,19,21,14,4⟩,⟨1,12,16,6,0⟩,⟨14,15,8,13,18⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]

def row27055Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 18, 13, 20], 3⟩,
    .sector ⟨8, [6, 18, 13, 20, 2], 2⟩,
    .sector ⟨12, [4, 19, 9, 21], 2⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨20, [8, 13, 15, 10], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree27055 : CoherenceTree 12 := .split (206743370393976) (.box (.close 11 0x40323240423032103241214021303210327073407042)) (.box (.split 1 0x6031 0 7 (147957077777592) (.split 0 0x0 1 2 (92942171597226) (.close 12 0x312032403241214042303210324121404230321032412140) (.close 1 0x6120)) (.close 4 0x7062764270427420)))

set_option maxHeartbeats 2000000 in
theorem tree27055_checked : tree27055.withAngles (PackedGram.pattern row27055Code.edges)
    (row27055Orientation : OrientationData 12).signs row27055Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27055 : FaceCase 12 Order12.bounds tab12 where
  index := 27055
  code := row27055Code
  orientation := row27055Orientation
  cuts := row27055Cuts
  tree := tree27055
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27055_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
