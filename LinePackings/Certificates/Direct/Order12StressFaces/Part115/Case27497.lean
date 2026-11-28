module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27497

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27497Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjGH,bHkl,clE,cEFK,dKj,diLe,fHI,fJg",12,0x205000a10010140004028408400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x4a063,0x46673,0x6de484,0x9d9894,0x51ea3,0x169c68a5,0x3aab3,0x1584aeb5]⟩

def row27497Orientation : OrientationData 12 := .unsigned

def row27497Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 12, 14], 2⟩,
    .sector ⟨6, [16, 18, 2, 0], 2⟩,
    .sector ⟨10, [2, 15, 20, 22], 2⟩,
    .sector ⟨14, [9, 11, 21, 4], 2⟩,
    .sector ⟨18, [16, 23, 8, 6], 2⟩]

def tree27497 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0xa18484a1)) (.box (.close 6 0x721071a571a4a18484a1a481))

set_option maxHeartbeats 2000000 in
theorem tree27497_checked : tree27497.withAngles (PackedGram.pattern row27497Code.edges)
    (row27497Orientation : OrientationData 12).signs row27497Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27497 : FaceCase 12 Order12.bounds tab12 where
  index := 27497
  code := row27497Code
  orientation := row27497Orientation
  cuts := row27497Cuts
  tree := tree27497
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
