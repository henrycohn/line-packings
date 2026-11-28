module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 9405

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row9405Code : RotationCode := ⟨"12 bcd,ade,afg,ahib,biGj,cjHk,cIEl,dlFK,dKGe,eLf,fHI,gJh",12,0x214000a10000500214021008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x95da84,0x36083,0x45893,0x65a694,0x51ea3,0x7de4a4,0x9d9cb4,0x3aab3]⟩

def row9405Orientation : OrientationData 12 := .unsigned

def row9405Cuts : List (AngleCut 12) := [.sector ⟨8, [16, 13, 18, 2], 2⟩,
    .sector ⟨10, [18, 15, 20, 4], 2⟩,
    .sector ⟨12, [17, 9, 22, 4], 2⟩,
    .sector ⟨14, [22, 11, 21, 6], 2⟩]

def tree9405 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0xa9b8ba98)) (.box (.close 4 0x98bab8a9a9b8ba98))

set_option maxHeartbeats 2000000 in
theorem tree9405_checked : tree9405.withAngles (PackedGram.pattern row9405Code.edges)
    (row9405Orientation : OrientationData 12).signs row9405Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case9405 : FaceCase 12 Order12.bounds tab12 where
  index := 9405
  code := row9405Code
  orientation := row9405Orientation
  cuts := row9405Cuts
  tree := tree9405
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9405_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
