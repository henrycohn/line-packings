module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26725

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26725Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdij,bHk,ckl,clFi,dhKe,eKL,fIJg,gJh",12,0x214002850000100414020400400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x14fbc9026,0x1d233,0x133b39636,0x759844,0x6dde54,0x22063,0x45273,0x956084,0x8d2694,0xa45ea4,0x742ab4,0xb4e8c4,0xacaed4]⟩

def row26725Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540204508010000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,18,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,19,18,23,2⟩,⟨7,11,23,15,2⟩,⟨16,5,15,17,1⟩,⟨16,15,17,20,9⟩,⟨18,9,19,22,3⟩,⟨1,17,14,16,0⟩,⟨1,12,16,6,0⟩,⟨19,4,21,13,1⟩,⟨5,3,1,7,3⟩,⟨5,13,7,17,1⟩,⟨9,8,9,3,7⟩]

def row26725Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨10, [2, 15, 20], 1⟩,
    .sector ⟨14, [4, 22, 11, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree26725 : CoherenceTree 12 := .box (.close 11 0x81208041812080418120803181208043827180412150)

set_option maxHeartbeats 2000000 in
theorem tree26725_checked : tree26725.withAngles (PackedGram.pattern row26725Code.edges)
    (row26725Orientation : OrientationData 12).signs row26725Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26725 : FaceCase 12 Order12.bounds tab12 where
  index := 26725
  code := row26725Code
  orientation := row26725Orientation
  cuts := row26725Cuts
  tree := tree26725
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26725_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
