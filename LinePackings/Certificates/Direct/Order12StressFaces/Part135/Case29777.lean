module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 29777

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row29777Code : RotationCode := ⟨"12 bcd,adef,aghi,ajkb,bkH,bIl,clKh,cgEi,chFj,diL,dGe,fJg",12,0x205000085010040481048400400404145,[0x8cb28406,0x6940805,0x8c03,0x1c613,0x6bbb4a16,0x58cce15,0x450c24,0xa8bd025,0x3d5234,0x9741635,0x39843,0x41c43,0x35e53,0x3e253,0x146de465,0x13b32a75,0x7b6884,0xab1c94,0xb4e2a4,0x84aeb4]⟩

def row29777Orientation : OrientationData 12 := .unsigned

def row29777Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 18, 20, 2], 2⟩,
    .sector ⟨12, [4, 22, 21, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 16], 2⟩]

def tree29777 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x42a0a240)) (.box (.close 4 0x40a2a04242a0a240))

set_option maxHeartbeats 2000000 in
theorem tree29777_checked : tree29777.withAngles (PackedGram.pattern row29777Code.edges)
    (row29777Orientation : OrientationData 12).signs row29777Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case29777 : FaceCase 12 Order12.bounds tab12 where
  index := 29777
  code := row29777Code
  orientation := row29777Orientation
  cuts := row29777Cuts
  tree := tree29777
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29777_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
