module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26371

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26371Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,clEJ,cJKi,dhL,eGHf,fHl,gkI",12,0x48400021000a500404000408400444145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0x74d844,0x6c9e54,0x86de065,0x11b31275,0x49a83,0x32693,0xa3e4a4,0x9baab4,0x85eae4,0xa5a2f4]⟩

def row26371Orientation : OrientationData 12 := .signed 0x1700c200000071002000000000000000000000000000000000000000000000000000000000000000000000000000004046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,19,20,22,0⟩,⟨0,13,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨16,11,18,15,5⟩,⟨19,5,15,17,1⟩,⟨13,8,7,9,3⟩,⟨13,15,9,12,7⟩,⟨10,17,19,14,4⟩,⟨1,18,14,16,0⟩,⟨1,12,16,6,0⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨8,9,3,9,7⟩]

def row26371Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨8, [2, 6, 13, 18], 2⟩,
    .sector ⟨12, [4, 22, 9, 19], 2⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨18, [8, 13, 15, 10], 2⟩,
    .fan ⟨6,8,2,0⟩]

def tree26371 : CoherenceTree 12 := .split (206743370393976) (.box (.close 11 0x40323240423032103241214021303210327073407042)) (.box (.split 1 0x2160 0 7 (147957077777592) (.split 2 0x73407042 1 2 (92942171597226) (.close 12 0x312032403241214042303210324121404230321032412140) (.close 8 0x10323271714021407130213073203210)) (.close 3 0x207470427420)))

set_option maxHeartbeats 2000000 in
theorem tree26371_checked : tree26371.withAngles (PackedGram.pattern row26371Code.edges)
    (row26371Orientation : OrientationData 12).signs row26371Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26371 : FaceCase 12 Order12.bounds tab12 where
  index := 26371
  code := row26371Code
  orientation := row26371Orientation
  cuts := row26371Cuts
  tree := tree26371
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26371_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
