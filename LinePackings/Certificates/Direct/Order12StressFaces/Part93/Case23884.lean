module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 23884

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row23884Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfJK,cKi,dhL,dLG,eGH,eIJf",12,0x281400284002040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x559024,0xf3655236,0x4dd634,0x31443,0x755844,0x2da53,0x6d1e54,0x95e064,0x8da674,0x168be885,0x15742e95,0x64eca4,0xbc9ab4]⟩

def row23884Orientation : OrientationData 12 := .signed 0x10d91c6c8c7000000136470000000000000000000000000000000000000000000064241c00000000000918470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a241c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,22,2⟩,⟨7,18,22,10,2⟩,⟨10,11,12,4,10⟩,⟨1,17,14,16,0⟩,⟨1,14,16,6,0⟩,⟨6,19,18,13,2⟩,⟨6,13,13,20,2⟩,⟨16,5,15,17,1⟩,⟨16,15,17,22,7⟩,⟨18,8,19,12,3⟩,⟨17,9,9,23,3⟩,⟨19,12,11,13,5⟩,⟨5,3,1,7,3⟩,⟨5,4,5,1,3⟩]

def row23884Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨6, [18, 2, 0, 16], 1⟩,
    .sector ⟨10, [2, 22, 12, 4], 2⟩,
    .sector ⟨18, [6, 23, 13], 2⟩,
    .sector ⟨20, [8, 13, 15], 1⟩,
    .sector ⟨22, [8, 17, 19, 10], 2⟩]

def tree23884 : CoherenceTree 12 := .split (206743370393976) (.box (.close 3 0x619391606310)) (.box (.close 11 0x96106193609191606310619491646491946191609140))

set_option maxHeartbeats 2000000 in
theorem tree23884_checked : tree23884.withAngles (PackedGram.pattern row23884Code.edges)
    (row23884Orientation : OrientationData 12).signs row23884Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case23884 : FaceCase 12 Order12.bounds tab12 where
  index := 23884
  code := row23884Code
  orientation := row23884Orientation
  cuts := row23884Cuts
  tree := tree23884
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23884_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
