module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27682

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27682Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfkJ,cEl,dlKj,diGe,fLIg,hKi",12,0x850000850012140004008410400404145,[0x4628405,0xd0b38806,0x8c03,0x1c613,0x35b4a15,0xafbc4e16,0x448c24,0x154bbd026,0x3cd234,0x12eb55636,0xe4cd845,0xd921e55,0x4a063,0x46673,0x328a3,0x55ab3,0x9c68c4,0xac24d4,0x56d03,0x5e913]⟩

def row27682Orientation : OrientationData 12 := .unsigned

def row27682Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨16, [6, 22, 21, 18], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩]

def tree27682 : CoherenceTree 12 := .box (.close 2 0xa65353a6)

set_option maxHeartbeats 2000000 in
theorem tree27682_checked : tree27682.withAngles (PackedGram.pattern row27682Code.edges)
    (row27682Orientation : OrientationData 12).signs row27682Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27682 : FaceCase 12 Order12.bounds tab12 where
  index := 27682
  code := row27682Code
  orientation := row27682Orientation
  cuts := row27682Cuts
  tree := tree27682
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27682_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
