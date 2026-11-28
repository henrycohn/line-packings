module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27708

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27708Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJ,cEK,dKj,diLGe,fHIl,fkJg",12,0x605000a10012140004008400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x4a063,0x46673,0x5a8a3,0x56eb3,0x4ecc3,0x5e4d3,0x95eb04,0xa5a714]⟩

def row27708Orientation : OrientationData 12 := .unsigned

def row27708Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨20, [10, 15, 17, 22], 2⟩,
    .sector ⟨22, [10, 20, 19, 12], 2⟩]

def tree27708 : CoherenceTree 12 := .box (.close 2 0x98535398)

set_option maxHeartbeats 2000000 in
theorem tree27708_checked : tree27708.withAngles (PackedGram.pattern row27708Code.edges)
    (row27708Orientation : OrientationData 12).signs row27708Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27708 : FaceCase 12 Order12.bounds tab12 where
  index := 27708
  code := row27708Code
  orientation := row27708Orientation
  cuts := row27708Cuts
  tree := tree27708
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27708_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
