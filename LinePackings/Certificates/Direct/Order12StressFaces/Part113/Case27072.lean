module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27072

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27072Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdjk,bHl,cJK,cKFLi,dhL,eLG,eGH,fHIJ",12,0x2a1000284002100404020400400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0x755844,0x6d1e54,0x895e065,0x11b4d275,0xa36484,0x9b2a94,0x59ea3,0x3aeb3,0x42ee3,0x5a2f3]⟩

def row27072Orientation : OrientationData 12 := .unsigned

def row27072Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 18, 20, 2], 2⟩,
    .sector ⟨14, [21, 11, 23, 16, 4], 1⟩,
    .sector ⟨14, [21, 11, 23, 16, 4], 3⟩,
    .fan ⟨22,10,15,17⟩]

def tree27072 : CoherenceTree 12 := .box (.close 6 0x53a8a385a583a85353a8a385)

set_option maxHeartbeats 2000000 in
theorem tree27072_checked : tree27072.withAngles (PackedGram.pattern row27072Code.edges)
    (row27072Orientation : OrientationData 12).signs row27072Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27072 : FaceCase 12 Order12.bounds tab12 where
  index := 27072
  code := row27072Code
  orientation := row27072Orientation
  cuts := row27072Cuts
  tree := tree27072
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
