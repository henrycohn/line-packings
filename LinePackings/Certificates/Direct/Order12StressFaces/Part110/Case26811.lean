module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26811

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26811Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdij,bkHl,clJ,cKFi,dhLe,eGk,fjH,fIg",12,0x85001210002100414020400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xeacd845,0xd951e55,0x22063,0x45273,0x126de085,0x11b32695,0xb45ea4,0x3e8a3,0x55cb3,0x742eb4]⟩

def row26811Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540204508010000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,22,0⟩,⟨0,15,22,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,11,18,20,2⟩,⟨7,17,20,10,2⟩,⟨16,5,15,17,1⟩,⟨15,9,9,19,3⟩,⟨15,13,17,9,7⟩,⟨10,18,21,14,4⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,4,23,13,1⟩,⟨5,3,1,7,3⟩,⟨9,8,9,3,7⟩]

def row26811Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨10, [2, 20, 15, 22], 2⟩,
    .sector ⟨14, [4, 21, 11, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree26811 : CoherenceTree 12 := .box (.close 11 0x81208041812080418120803181208043827180412150)

set_option maxHeartbeats 2000000 in
theorem tree26811_checked : tree26811.withAngles (PackedGram.pattern row26811Code.edges)
    (row26811Orientation : OrientationData 12).signs row26811Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26811 : FaceCase 12 Order12.bounds tab12 where
  index := 26811
  code := row26811Code
  orientation := row26811Orientation
  cuts := row26811Cuts
  tree := tree26811
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26811_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
