module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 22723

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row22723Code : RotationCode := ⟨"12 bcd,adef,afgh,aijb,bjHk,bkgc,cfJ,cEl,dlj,diGe,eLf,hKi",12,0x850000014012140004008410401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x551024,0x3cd234,0x4d5634,0x31443,0xe4cd845,0x2da53,0xd921e55,0x4a063,0x46673,0xa5de84,0x75aa94,0x1938de8a6,0x2b6849ab6]⟩

def row22723Orientation : OrientationData 12 := .unsigned

def row22723Cuts : List (AngleCut 12) := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨10, [2, 20, 12, 4], 2⟩,
    .sector ⟨18, [6, 16, 13, 8], 2⟩]

def tree22723 : CoherenceTree 12 := .box (.close 2 0x10636310)

set_option maxHeartbeats 2000000 in
theorem tree22723_checked : tree22723.withAngles (PackedGram.pattern row22723Code.edges)
    (row22723Orientation : OrientationData 12).signs row22723Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case22723 : FaceCase 12 Order12.bounds tab12 where
  index := 22723
  code := row22723Code
  orientation := row22723Orientation
  cuts := row22723Cuts
  tree := tree22723
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22723_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
