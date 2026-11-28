module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30301

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30301Code : RotationCode := ⟨"12 bcd,aef,afg,ahi,biGj,bjklc,clEh,dgJK,dKLe,eHf,fHI,fIg",12,0x85000a10008500014041008401404045,[0x228404,0x6730805,0x2440c05,0x78a4615,0x1aca14,0x56bce15,0x549024,0x4cd634,0x659444,0x5dda54,0x855c64,0x7d2274,0x93da84,0x6de084,0x8d9894,0x63a694,0xa3e4a4,0xb468a4,0x9baab4,0xac2eb4]⟩

def row30301Orientation : OrientationData 12 := .signed 0x3100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,10,6,16,0⟩,⟨2,13,16,8,0⟩,⟨6,12,8,18,2⟩,⟨6,16,18,10,2⟩,⟨8,17,10,22,4⟩,⟨8,14,22,12,4⟩,⟨1,15,12,14,0⟩,⟨10,18,14,21,6⟩,⟨10,19,21,16,6⟩,⟨13,9,23,13,5⟩,⟨12,5,13,15,1⟩,⟨16,11,15,20,7⟩,⟨14,3,17,9,1⟩,⟨15,7,9,19,3⟩,⟨9,4,11,5,1⟩]

def row30301Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 2⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨10, [2, 18, 20, 22, 4], 1⟩,
    .sector ⟨10, [2, 18, 20, 22, 4], 3⟩,
    .sector ⟨10, [2, 18, 20, 22, 4], 4⟩,
    .sector ⟨10, [18, 20, 22, 4, 2], 2⟩,
    .sector ⟨10, [18, 20, 22, 4, 2], 3⟩,
    .sector ⟨10, [22, 4, 2, 18, 20], 1⟩,
    .sector ⟨14, [6, 12, 19, 21], 2⟩,
    .sector ⟨16, [6, 21, 23, 8], 2⟩]

def tree30301 : CoherenceTree 12 := .box (.close 7 0xb932923121303120321032b931b9)

set_option maxHeartbeats 2000000 in
theorem tree30301_checked : tree30301.withAngles (PackedGram.pattern row30301Code.edges)
    (row30301Orientation : OrientationData 12).signs row30301Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30301 : FaceCase 12 Order12.bounds tab12 where
  index := 30301
  code := row30301Code
  orientation := row30301Orientation
  cuts := row30301Cuts
  tree := tree30301
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
