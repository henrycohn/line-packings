module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23885

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23885Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfJK,cKi,dhLj,diG,eGH,eIf",12,0x81400284012040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x559024,0xf3655236,0x4dd634,0x31443,0x755844,0x2da53,0x6d1e54,0x4a063,0x46673,0x168be885,0x15742e95,0xc9c6ca5,0x17849ab5]⟩

def row23885Orientation : OrientationData 12 := .signed 0x6c8c7000000000000000000000000000000000000000000000000000000000000000000000000918470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006288b00000000000000000000000000000000000000169847000000000000000000000000000000000000000000000000000000000000122841404504000000000000000000000000000000000000000000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,22,2⟩,⟨7,18,22,10,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,16,0⟩,⟨1,14,16,6,0⟩,⟨6,19,18,13,2⟩,⟨6,13,13,20,2⟩,⟨16,5,15,17,1⟩,⟨18,15,17,19,7⟩,⟨18,8,19,12,3⟩,⟨17,9,9,23,3⟩,⟨19,12,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row23885Cuts : List (AngleCut 12) := [.sector ⟨0, [4, 6, 2], 1⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .sector ⟨18, [6, 16, 13], 2⟩]

def tree23885 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x619391606310)) (.box (.close 27 0x106260919061219091606193605291323251502121909160631061939163632121909160213063103210619391639160216021306310))

set_option maxHeartbeats 2000000 in
theorem tree23885_checked : tree23885.withAngles (PackedGram.pattern row23885Code.edges)
    (row23885Orientation : OrientationData 12).signs row23885Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23885 : FaceCase 12 Order12.bounds tab12 where
  index := 23885
  code := row23885Code
  orientation := row23885Orientation
  cuts := row23885Cuts
  tree := tree23885
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23885_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
