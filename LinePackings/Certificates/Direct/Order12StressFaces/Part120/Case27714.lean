module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 27714

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row27714Code : RotationCode := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJh,cgEK,dKL,dLGe,fHI,fIJg",12,0x285000a10002140004048400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x39843,0x35e53,0x95e064,0x8da674,0x7b6484,0x9b1c94,0xb468a4,0xac2eb4,0x4ecc3,0x5e4d3]⟩

def row27714Orientation : OrientationData 12 := .unsigned

def row27714Cuts : List (AngleCut 12) := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 16, 18, 2], 2⟩,
    .sector ⟨12, [4, 22, 19, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 21], 2⟩]

def tree27714 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x42909240)) (.box (.close 4 0x4092904242909240))

set_option maxHeartbeats 2000000 in
theorem tree27714_checked : tree27714.withAngles (PackedGram.pattern row27714Code.edges)
    (row27714Orientation : OrientationData 12).signs row27714Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case27714 : FaceCase 12 Order12.bounds tab12 where
  index := 27714
  code := row27714Code
  orientation := row27714Orientation
  cuts := row27714Cuts
  tree := tree27714
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27714_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
