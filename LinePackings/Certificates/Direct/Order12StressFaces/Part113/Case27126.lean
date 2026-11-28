module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27126

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27126Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdjk,bkl,cJK,cKLi,dhL,eLG,eGHf,fHIJ",12,0x2a1000294002100404000400400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x755844,0x6d1e54,0x895e065,0x11b4d275,0xa36484,0x9b2a94,0xb3e8a4,0xabaeb4,0x42ee3,0x5a2f3]⟩

def row27126Orientation : OrientationData 12 := .unsigned

def row27126Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨14, [21, 23, 16, 4], 2⟩,
    .sector ⟨22, [10, 15, 17, 19], 2⟩]

def tree27126 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x85a3a853)) (.box (.close 4 0x53a8a38585a3a853))

set_option maxHeartbeats 2000000 in
theorem tree27126_checked : tree27126.withAngles (PackedGram.pattern row27126Code.edges)
    (row27126Orientation : OrientationData 12).signs row27126Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27126 : FaceCase 12 Order12.bounds tab12 where
  index := 27126
  code := row27126Code
  orientation := row27126Orientation
  cuts := row27126Cuts
  tree := tree27126
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
