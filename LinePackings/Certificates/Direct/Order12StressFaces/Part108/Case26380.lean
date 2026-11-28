module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26380

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26380Code : RotationCode := ⟨"12 bcd,adef,agh,aieb,bdGj,bjkl,clE,cJKi,dhK,eHf,fHIl,fkg",12,0x405000a10008500404000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x10dbd6066,0x234b31276,0xa3e4a4,0x5a8a3,0x9baab4,0x56eb3,0x42ae3,0x522f3]⟩

def row26380Orientation : OrientationData 12 := .unsigned

def row26380Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨8, [6, 13, 18, 2], 2⟩,
    .sector ⟨14, [19, 21, 16, 4], 2⟩,
    .sector ⟨20, [10, 15, 17, 22], 2⟩]

def tree26380 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x85939853)) (.box (.close 4 0x5398938585939853))

set_option maxHeartbeats 2000000 in
theorem tree26380_checked : tree26380.withAngles (PackedGram.pattern row26380Code.edges)
    (row26380Orientation : OrientationData 12).signs row26380Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26380 : FaceCase 12 Order12.bounds tab12 where
  index := 26380
  code := row26380Code
  orientation := row26380Orientation
  cuts := row26380Cuts
  tree := tree26380
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
