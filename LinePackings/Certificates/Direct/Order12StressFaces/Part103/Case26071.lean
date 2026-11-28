module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 26071

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row26071Code : RotationCode := ⟨"12 bcd,adef,agh,ahijb,bjk,bkl,clJ,cKd,dKL,dGe,eHIlf,fkIg",12,0x485000a14002140004001400400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d54cd846,0x1b2451e56,0x855c64,0x126de065,0x7d2274,0x11b32675,0x5a8a3,0x56eb3,0x5eb03,0x52d13]⟩

def row26071Orientation : OrientationData 12 := .unsigned

def row26071Cuts : List (AngleCut 12) := [.sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 1⟩,
    .sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨20, [15, 17, 22, 10, 8], 3⟩,
    .fan ⟨22,10,20,17⟩]

def tree26071 : CoherenceTree 12 := .box (.close 4 0x7185817587537581)

set_option maxHeartbeats 2000000 in
theorem tree26071_checked : tree26071.withAngles (PackedGram.pattern row26071Code.edges)
    (row26071Orientation : OrientationData 12).signs row26071Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case26071 : FaceCase 12 Order12.bounds tab12 where
  index := 26071
  code := row26071Code
  orientation := row26071Orientation
  cuts := row26071Cuts
  tree := tree26071
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26071_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
