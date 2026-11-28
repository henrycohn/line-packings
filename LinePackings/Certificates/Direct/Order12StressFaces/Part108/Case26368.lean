module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26368

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26368Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,clE,cJKi,dhKL,eHf,fHIl,gkI",12,0x484000a10008500404000408400444145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0xa3e4a4,0x9baab4,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩

def row26368Orientation : OrientationData 12 := .unsigned

def row26368Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨14, [19, 21, 16, 4], 2⟩,
    .sector ⟨20, [10, 15, 17, 22], 2⟩]

def tree26368 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x85939853)) (.box (.close 4 0x5398938585939853))

set_option maxHeartbeats 2000000 in
theorem tree26368_checked : tree26368.withAngles (PackedGram.pattern row26368Code.edges)
    (row26368Orientation : OrientationData 12).signs row26368Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26368 : FaceCase 12 Order12.bounds tab12 where
  index := 26368
  code := row26368Code
  orientation := row26368Orientation
  cuts := row26368Cuts
  tree := tree26368
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
