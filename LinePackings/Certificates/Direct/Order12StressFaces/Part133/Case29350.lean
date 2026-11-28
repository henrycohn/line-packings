module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29350

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29350Code : RotationCode := ⟨"12 bcd,adef,aghi,aijkb,bkH,blg,cfK,cEL,cLd,dLk,djGe,fHIJ",12,0x2a1001085000040005008410400404145,[0x4628405,0x340804,0x8c03,0x1c613,0x35b4a15,0x2c4e14,0x450c24,0xab3d025,0x3d5234,0x975d635,0xe4d5845,0x85dc44,0xda21e55,0x7da254,0x95e064,0x52463,0x8da674,0x4ea73,0xcaceca5,0x17951ab5]⟩

def row29350Orientation : OrientationData 12 := .unsigned

def row29350Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 12, 14, 16], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 2⟩,
    .sector ⟨6, [0, 16, 18, 20, 2], 3⟩,
    .sector ⟨6, [18, 20, 2, 0, 16], 2⟩,
    .sector ⟨20, [18, 13, 8, 6], 2⟩,
    .sector ⟨22, [15, 17, 19, 10], 2⟩]

def tree29350 : CoherenceTree 12 := .box (.close 4 0x40a9907440919470)

set_option maxHeartbeats 2000000 in
theorem tree29350_checked : tree29350.withAngles (PackedGram.pattern row29350Code.edges)
    (row29350Orientation : OrientationData 12).signs row29350Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29350 : FaceCase 12 Order12.bounds tab12 where
  index := 29350
  code := row29350Code
  orientation := row29350Orientation
  cuts := row29350Cuts
  tree := tree29350
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29350_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
