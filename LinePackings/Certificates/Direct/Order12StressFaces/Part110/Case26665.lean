module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26665

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26665Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdiGj,bkl,clEJ,cKi,dhLe,eGk,fjH,fIg",12,0x85001210002100414000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xeacd845,0xd951e55,0x22063,0x45273,0x49a83,0x6de084,0x8d9894,0x32693,0x168be8a5,0x15742eb5]⟩

def row26665Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004046046080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,18,10,22,0⟩,⟨0,16,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,11,18,20,2⟩,⟨18,5,15,17,1⟩,⟨16,17,9,12,17⟩,⟨16,13,17,9,7⟩,⟨10,9,19,21,3⟩,⟨10,19,21,14,4⟩,⟨1,12,16,6,0⟩,⟨14,15,8,13,16⟩,⟨11,4,13,5,1⟩,⟨5,3,1,7,3⟩,⟨13,8,7,9,3⟩]

def row26665Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 12, 14], 1⟩,
    .sector ⟨8, [2, 6, 16, 13, 18], 3⟩,
    .sector ⟨14, [4, 21, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree26665 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x812080412160)) (.box (.close 3 0x812080412160))

set_option maxHeartbeats 2000000 in
theorem tree26665_checked : tree26665.withAngles (PackedGram.pattern row26665Code.edges)
    (row26665Orientation : OrientationData 12).signs row26665Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26665 : FaceCase 12 Order12.bounds tab12 where
  index := 26665
  code := row26665Code
  orientation := row26665Orientation
  cuts := row26665Cuts
  tree := tree26665
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26665_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
