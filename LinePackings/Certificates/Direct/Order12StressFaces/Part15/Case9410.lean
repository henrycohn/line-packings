module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 9410

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row9410Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,biGj,cjHk,ckEl,dlFi,dhKe,eLf,fIg,gJh",12,0x214000850000500414021008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0x651444,0x5d5a54,0x41c63,0x3e273,0x95da84,0x6d6084,0x8d1894,0x65a694,0xa45ea4,0x7de4a4,0x9d9cb4,0x742ab4]⟩

def row9410Orientation : OrientationData 12 := .signed 0x16514900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100200000020801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,12,8,18,0⟩,⟨0,17,18,10,0⟩,⟨0,8,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,10,6,16,2⟩,⟨6,13,16,8,2⟩,⟨12,5,13,23,1⟩,⟨17,16,15,10,17⟩,⟨8,14,20,12,4⟩,⟨1,15,12,22,0⟩,⟨1,18,22,14,0⟩,⟨10,19,14,16,6⟩,⟨13,9,21,13,5⟩,⟨5,3,1,7,3⟩,⟨5,11,7,15,1⟩,⟨5,4,5,1,3⟩,⟨14,7,17,9,3⟩]

def row9410Cuts : List (AngleCut 12) := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨10, [4, 18, 15, 20], 2⟩,
    .sector ⟨12, [4, 20, 9, 22], 2⟩,
    .sector ⟨14, [6, 22, 11, 16], 2⟩,
    .sector ⟨16, [6, 14, 21, 8], 2⟩,
    .sector ⟨16, [14, 21, 8, 6], 2⟩,
    .sector ⟨18, [8, 23, 10], 2⟩,
    .sector ⟨20, [10, 17, 12], 2⟩,
    .sector ⟨22, [12, 19, 14], 2⟩]

def tree9410 : CoherenceTree 12 := .box (.close 5 0x312032a5a26565742174)

set_option maxHeartbeats 2000000 in
theorem tree9410_checked : tree9410.withAngles (PackedGram.pattern row9410Code.edges)
    (row9410Orientation : OrientationData 12).signs row9410Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case9410 : FaceCase 12 Order12.bounds tab12 where
  index := 9410
  code := row9410Code
  orientation := row9410Orientation
  cuts := row9410Cuts
  tree := tree9410
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
