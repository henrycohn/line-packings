module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22651

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22651Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjH,bkgc,cflh,cgEi,dhK,dLe,fIl,gkJ",12,0x604000810000140404048410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x1548bd026,0x3cd234,0x12e855636,0x31443,0x39843,0x2da53,0x35e53,0x12bd6065,0x11a5a675,0xf6de485,0x13b31c95,0x65a8a4,0xaddab4]⟩

def row22651Orientation : OrientationData 12 := .signed 0x545e800000000000000000145e8000000000000000000000000000000000000000000000000000000022252000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000789480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,15,2⟩,⟨7,5,15,17,1⟩,⟨7,15,17,20,2⟩,⟨7,18,20,10,2⟩,⟨10,11,12,4,10⟩,⟨1,9,14,16,0⟩,⟨1,14,16,6,0⟩,⟨16,19,23,13,8⟩,⟨16,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩,⟨15,8,7,19,3⟩,⟨15,17,19,22,7⟩,⟨19,12,11,13,5⟩]

def row22651Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 3⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 15], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 3⟩,
    .sector ⟨20, [10, 17, 22], 1⟩,
    .fan ⟨12,14,4,10⟩]

def tree22651 : CoherenceTree 12 := .box (.close 27 0x735253717361631032103276217673856385718561738163857163715371736121306310321021767385718586718571635171602130)

set_option maxHeartbeats 2000000 in
theorem tree22651_checked : tree22651.withAngles (PackedGram.pattern row22651Code.edges)
    (row22651Orientation : OrientationData 12).signs row22651Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22651 : FaceCase 12 Order12.bounds tab12 where
  index := 22651
  code := row22651Code
  orientation := row22651Orientation
  cuts := row22651Cuts
  tree := tree22651
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22651_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
