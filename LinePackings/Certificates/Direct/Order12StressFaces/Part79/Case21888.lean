module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 21888

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row21888Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bGH,bklc,clJE,cEi,dhK,dLG,fIl,fkJg",12,0x605000810002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x1548bd026,0x79b1235,0x12e855636,0x659444,0x725844,0x5dda54,0x6a1e54,0x12bd6065,0x11a5a675,0x5a8a3,0x56eb3,0x4ecc3,0x5e4d3]⟩

def row21888Orientation : OrientationData 12 := .signed 0x122841404504508010000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,15,2⟩,⟨7,5,15,17,1⟩,⟨7,15,17,20,2⟩,⟨7,16,20,10,2⟩,⟨10,18,22,12,4⟩,⟨10,11,12,4,9⟩,⟨1,9,14,16,0⟩,⟨1,14,16,6,0⟩,⟨6,19,18,13,2⟩,⟨13,12,13,5,8⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨9,17,11,21,3⟩]

def row21888Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 1⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 9], 2⟩,
    .sector ⟨22, [10, 20, 19, 12], 2⟩]

def tree21888 : CoherenceTree 12 := .box (.split 6 0x213032102130321021303210 0 5 (146336545161968) (.close 11 0x90535092905220515021215021305320321050922150) (.close 5 0x52909250952050929052))

set_option maxHeartbeats 2000000 in
theorem tree21888_checked : tree21888.withAngles (PackedGram.pattern row21888Code.edges)
    (row21888Orientation : OrientationData 12).signs row21888Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case21888 : FaceCase 12 Order12.bounds tab12 where
  index := 21888
  code := row21888Code
  orientation := row21888Orientation
  cuts := row21888Cuts
  tree := tree21888
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
