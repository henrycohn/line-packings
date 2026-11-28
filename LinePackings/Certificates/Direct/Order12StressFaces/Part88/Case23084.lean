module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23084

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23084Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJh,cgK,dKL,dLGe,eHI,fIJg",12,0x285000a04002140004040400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x39843,0x5dda54,0x35e53,0x95e064,0x8da674,0x147b6485,0x1363aa95,0x4ecc3,0x5e4d3]⟩

def row23084Orientation : OrientationData 12 := .signed 0x122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,20,2⟩,⟨7,5,20,17,1⟩,⟨7,15,17,22,2⟩,⟨10,18,22,12,4⟩,⟨10,11,12,4,10⟩,⟨1,17,14,21,0⟩,⟨1,9,21,16,0⟩,⟨1,14,16,6,0⟩,⟨16,19,18,13,8⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨9,12,11,23,3⟩]

def row23084Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨22, [10, 17, 19, 12], 2⟩]

def tree23084 : CoherenceTree 12 := .box (.split 6 0x213032102130321021303210 0 5 (146336545161968) (.close 11 0x90535092905220515021215021305320321050922150) (.close 5 0x52909250952050929052))

set_option maxHeartbeats 2000000 in
theorem tree23084_checked : tree23084.withAngles (PackedGram.pattern row23084Code.edges)
    (row23084Orientation : OrientationData 12).signs row23084Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23084 : FaceCase 12 Order12.bounds tab12 where
  index := 23084
  code := row23084Code
  orientation := row23084Orientation
  cuts := row23084Cuts
  tree := tree23084
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23084_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
