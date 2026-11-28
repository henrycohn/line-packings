module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26013

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26013Code : RotationCode := ⟨"12 bcd,adef,agh,ahijb,bjGk,bkl,clE,cKid,dhLj,die,eHf,fIg",12,0x85000214010140404001408400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0xeaa5845,0xd451e55,0x41c63,0x4a063,0x3e273,0x46673,0xdbc2485,0x138d9895,0x168be8a5,0x15742eb5]⟩

def row26013Orientation : OrientationData 12 := .signed 0x1b24440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001019c2000000000000000000000000000000000000000000000000004b08b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,17,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,11,8,20,2⟩,⟨18,14,15,17,7⟩,⟨17,15,17,19,7⟩,⟨17,8,19,9,3⟩,⟨10,9,9,21,3⟩,⟨10,19,21,14,4⟩,⟨1,12,14,6,0⟩,⟨6,13,6,18,2⟩,⟨6,16,18,8,2⟩,⟨11,5,5,15,1⟩,⟨11,4,13,5,1⟩,⟨8,3,7,3,1⟩]

def row26013Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 3⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 18, 13, 20], 1⟩,
    .sector ⟨8, [2, 18, 13, 20], 2⟩,
    .sector ⟨8, [18, 13, 20, 2], 1⟩,
    .sector ⟨12, [4, 22, 9], 2⟩,
    .sector ⟨14, [4, 21, 16, 6], 2⟩,
    .sector ⟨18, [16, 8, 6], 1⟩,
    .fan ⟨16,18,6,14⟩]

def tree26013 : CoherenceTree 12 := .split (206743370393976) (.box (.close 27 0x312032979264428184904280213032103297807370923298926492839273428182718490218032104081967182717621849032802180)) (.split (208221114021707) (.box (.close 11 0x31203297928032989264428196718271762184902180)) (.box (.close 24 0x321032979264428142802130329792738073709232989264928392734281849021803210408196718271762184902180)))

set_option maxHeartbeats 2000000 in
theorem tree26013_checked : tree26013.withAngles (PackedGram.pattern row26013Code.edges)
    (row26013Orientation : OrientationData 12).signs row26013Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26013 : FaceCase 12 Order12.bounds tab12 where
  index := 26013
  code := row26013Code
  orientation := row26013Orientation
  cuts := row26013Cuts
  tree := tree26013
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
