module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26751

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26751Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdij,bjHk,ckl,clFi,dhKe,eLf,fIg,gJh",12,0x214000850000500414020400400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0x759844,0x6dde54,0x22063,0x45273,0x2576d6086,0x23465a696,0xa45ea4,0x7de4a4,0x9d9cb4,0x742ab4]⟩

def row26751Orientation : OrientationData 12 := .signed 0x2040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540204508010000000000000000000000000000000000000000000000000020801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,16,10,20,0⟩,⟨0,15,20,12,0⟩,⟨0,10,12,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,14,8,18,2⟩,⟨7,17,18,10,2⟩,⟨16,5,15,17,1⟩,⟨15,9,9,19,3⟩,⟨15,18,19,22,9⟩,⟨15,13,17,9,7⟩,⟨1,19,14,16,0⟩,⟨1,12,16,6,0⟩,⟨14,4,21,13,1⟩,⟨14,11,13,23,5⟩,⟨5,3,1,7,3⟩,⟨9,8,9,3,7⟩]

def row26751Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨10, [2, 18, 15, 20], 2⟩,
    .sector ⟨14, [4, 22, 11, 16], 2⟩,
    .fan ⟨6,8,2,0⟩,
    .fan ⟨8,2,6,16⟩]

def tree26751 : CoherenceTree 12 := .box (.close 11 0x81208041812080418120803181208043827180412150)

set_option maxHeartbeats 2000000 in
theorem tree26751_checked : tree26751.withAngles (PackedGram.pattern row26751Code.edges)
    (row26751Orientation : OrientationData 12).signs row26751Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26751 : FaceCase 12 Order12.bounds tab12 where
  index := 26751
  code := row26751Code
  orientation := row26751Orientation
  cuts := row26751Cuts
  tree := tree26751
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26751_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
