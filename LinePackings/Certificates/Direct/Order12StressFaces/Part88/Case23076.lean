module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23076

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23076Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJK,cKi,dhL,dLGe,eGH,fIJg",12,0x285000284002140404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x2ad17d1027,0x3cd234,0x26ae85d637,0x659444,0x755844,0x5dda54,0x6d1e54,0x95e064,0x8da674,0xa36484,0x9b2a94,0x4ecc3,0x5e4d3]⟩

def row23076Orientation : OrientationData 12 := .signed 0x122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,13,20,15,2⟩,⟨7,5,15,17,1⟩,⟨7,15,17,22,2⟩,⟨10,18,22,12,4⟩,⟨10,11,12,4,10⟩,⟨1,9,14,16,0⟩,⟨1,14,16,6,0⟩,⟨16,19,18,13,8⟩,⟨13,12,13,5,11⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨18,17,19,12,9⟩]

def row23076Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 21], 2⟩,
    .sector ⟨22, [10, 17, 19, 12], 2⟩]

def tree23076 : CoherenceTree 12 := .box (.split 6 0x213032102130321021303210 0 5 (146336545161968) (.close 11 0x90535092905220515021215021305320321050922150) (.close 5 0x52909250952050929052))

set_option maxHeartbeats 2000000 in
theorem tree23076_checked : tree23076.withAngles (PackedGram.pattern row23076Code.edges)
    (row23076Orientation : OrientationData 12).signs row23076Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23076 : FaceCase 12 Order12.bounds tab12 where
  index := 23076
  code := row23076Code
  orientation := row23076Orientation
  cuts := row23076Cuts
  tree := tree23076
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23076_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
