module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23903

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23903Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfJh,cgKi,dhL,dGk,ejH,eIf",12,0x81401204002040404040410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x31443,0x39843,0x2da53,0x35e53,0x24d5de066,0x236532676,0x168be885,0x15742e95,0x7566c4,0x951ed4]⟩

def row23903Orientation : OrientationData 12 := .signed 0x341c220e20800000000000000000000006c0cf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd5bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,22,2⟩,⟨7,15,22,10,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,16,0⟩,⟨1,14,16,6,0⟩,⟨6,19,18,20,2⟩,⟨16,5,15,17,1⟩,⟨15,8,7,19,3⟩,⟨15,18,19,12,7⟩,⟨17,9,9,23,3⟩,⟨14,12,11,13,5⟩,⟨19,13,13,15,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row23903Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 1⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨10, [2, 22, 12, 4], 3⟩,
    .sector ⟨14, [4, 12, 21, 16], 3⟩,
    .sector ⟨14, [12, 21, 16, 4], 2⟩,
    .sector ⟨16, [6, 14, 23], 1⟩,
    .sector ⟨18, [6, 13, 20], 1⟩,
    .sector ⟨22, [17, 10, 8], 1⟩,
    .fan ⟨12,14,4,10⟩]

def tree23903 : CoherenceTree 12 := .box (.close 27 0x328732757365825353727352736182618160213032102176718585637162213032102176738571856375716585636381213063103210)

set_option maxHeartbeats 2000000 in
theorem tree23903_checked : tree23903.withAngles (PackedGram.pattern row23903Code.edges)
    (row23903Orientation : OrientationData 12).signs row23903Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23903 : FaceCase 12 Order12.bounds tab12 where
  index := 23903
  code := row23903Code
  orientation := row23903Orientation
  cuts := row23903Cuts
  tree := tree23903
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23903_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
