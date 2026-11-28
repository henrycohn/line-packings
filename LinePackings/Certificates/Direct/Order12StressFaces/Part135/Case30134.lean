module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30134

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30134Code : RotationCode := ⟨"12 bcd,aef,afg,agh,bij,bklc,cIJd,dJKL,eLG,eGHk,fjHl,fkHI",12,0x4a100121000a100210001001401404045,[0x228404,0x330804,0x910bb8c07,0x1df68a4617,0x1aca14,0x2b4e14,0xaa49025,0x99d5635,0xc8d9445,0xbbc1a55,0x74d864,0x6c9e74,0x936084,0x8b2694,0x5a8a3,0x56eb3,0x566e3,0x5eae3,0x4a8f3,0x52cf3]⟩

def row30134Orientation : OrientationData 12 := .unsigned

def row30134Cuts : List (AngleCut 12) := [.sector ⟨10, [20, 22, 4, 2], 2⟩,
    .sector ⟨12, [4, 17, 19, 6], 1⟩,
    .sector ⟨12, [4, 17, 19, 6], 3⟩,
    .sector ⟨12, [17, 19, 6, 4], 2⟩,
    .sector ⟨14, [6, 19, 21, 23], 2⟩,
    .sector ⟨18, [13, 15, 20, 8], 2⟩,
    .sector ⟨22, [20, 15, 17, 10], 2⟩]

def tree30134 : CoherenceTree 12 := .box (.close 7 0xa362a632a263a362a63232a632a8)

set_option maxHeartbeats 2000000 in
theorem tree30134_checked : tree30134.withAngles (PackedGram.pattern row30134Code.edges)
    (row30134Orientation : OrientationData 12).signs row30134Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30134 : FaceCase 12 Order12.bounds tab12 where
  index := 30134
  code := row30134Code
  orientation := row30134Orientation
  cuts := row30134Cuts
  tree := tree30134
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
