module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26357

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26357Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckE,cJl,dlK,eHLf,fLIg,hJKi",12,0xa50000850008500004000408400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x86d6065,0x11a31275,0xa5e4a4,0x9daab4,0x5a6e3,0x4aef3,0x56d03,0x5e913]⟩

def row26357Orientation : OrientationData 12 := .unsigned

def row26357Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨20, [10, 23, 17, 12], 2⟩,
    .sector ⟨22, [19, 21, 16, 14], 2⟩]

def tree26357 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x85939853)) (.box (.close 4 0x5398938585939853))

set_option maxHeartbeats 2000000 in
theorem tree26357_checked : tree26357.withAngles (PackedGram.pattern row26357Code.edges)
    (row26357Orientation : OrientationData 12).signs row26357Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26357 : FaceCase 12 Order12.bounds tab12 where
  index := 26357
  code := row26357Code
  orientation := row26357Orientation
  cuts := row26357Cuts
  tree := tree26357
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
