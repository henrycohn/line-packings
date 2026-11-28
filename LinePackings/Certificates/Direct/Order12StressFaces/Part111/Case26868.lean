module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26868

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26868Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdij,bkl,clJ,cKi,dhLe,eGk,fjH,fIg",12,0x85001210002100414000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xeacd845,0xd951e55,0x22063,0x45273,0x126de085,0x11b32695,0x168be8a5,0x15742eb5]⟩

def row26868Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,15,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,11,18,20,2⟩,⟨16,5,15,17,1⟩,⟨15,9,9,19,3⟩,⟨15,13,17,9,7⟩,⟨10,17,21,14,4⟩,⟨1,12,16,6,0⟩,⟨14,4,23,13,1⟩,⟨5,3,1,7,3⟩,⟨9,8,9,3,7⟩]

def row26868Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨14, [4, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree26868 : CoherenceTree 12 := .split (206743370393976) (.box (.close 5 0x81208043804121303210)) (.box (.close 5 0x81208043804121303210))

set_option maxHeartbeats 2000000 in
theorem tree26868_checked : tree26868.withAngles (PackedGram.pattern row26868Code.edges)
    (row26868Orientation : OrientationData 12).signs row26868Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26868 : FaceCase 12 Order12.bounds tab12 where
  index := 26868
  code := row26868Code
  orientation := row26868Orientation
  cuts := row26868Cuts
  tree := tree26868
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26868_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
