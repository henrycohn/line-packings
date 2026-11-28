module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face row 30546

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def row30546Code : RotationCode := ⟨"12 bcd,aef,afgh,ahij,bkI,blgc,cfJK,cKid,dhEL,dLG,eGH,fIJ",12,0x281000284002040424001410401404045,[0x228404,0x338804,0x9146c8c07,0x1e6caa4617,0x1aca14,0x2bce14,0xab45025,0x985d635,0x31443,0x755844,0x2da53,0x6d1e54,0x41c63,0x95e064,0x3e273,0x8da674,0x8be884,0xaba094,0x64eca4,0xbc9ab4]⟩

def row30546Orientation : OrientationData 12 := .unsigned

def row30546Cuts : List (AngleCut 12) := [.sector ⟨6, [14, 16, 18, 0], 2⟩,
    .sector ⟨10, [22, 12, 4, 2], 2⟩,
    .sector ⟨12, [4, 10, 19, 21], 2⟩,
    .sector ⟨16, [14, 9, 23, 6], 2⟩]

def tree30546 : CoherenceTree 12 := .split (206743370393976) (.box (.close 2 0x97b2b792)) (.box (.close 4 0x92b7b29797b2b792))

set_option maxHeartbeats 2000000 in
theorem tree30546_checked : tree30546.withAngles (PackedGram.pattern row30546Code.edges)
    (row30546Orientation : OrientationData 12).signs row30546Cuts (fun _ _ => false)
    Order12.bounds = true := by decide +kernel

def case30546 : FaceCase 12 Order12.bounds tab12 where
  index := 30546
  code := row30546Code
  orientation := row30546Orientation
  cuts := row30546Cuts
  tree := tree30546
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30546_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
