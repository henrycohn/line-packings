module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15

/-! # Ordered-face row 27688

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27688 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27688_0) (box27688_1)) (.split (204896190859312) (box27688_2) (box27688_3))) (.split (206004498580110) (.split (205635062673177) (box27688_4) (box27688_5)) (.split (206373934487043) (box27688_6) (box27688_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27688_8) (box27688_9)) (.split (207851678114774) (box27688_10) (box27688_11))) (.split (208959985835573) (.split (208590549928640) (box27688_12) (box27688_13)) (.split (209329421742506) (box27688_14) (box27688_15))))

theorem tree27688_checked : tree27688.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27688_0_checked box27688_1_checked) (CoherenceTree.withAngles_split_of box27688_2_checked box27688_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27688_4_checked box27688_5_checked) (CoherenceTree.withAngles_split_of box27688_6_checked box27688_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27688_8_checked box27688_9_checked) (CoherenceTree.withAngles_split_of box27688_10_checked box27688_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27688_12_checked box27688_13_checked) (CoherenceTree.withAngles_split_of box27688_14_checked box27688_15_checked))))

def case27688 : FaceCase 12 Order12.bounds tab12 where
  index := 27688
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfl,cEKi,dhK,dLe,fHIl,gkJ",12,0x604000a10000140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x1c99d9846,0x1b7921e56,0x12bd6065,0x11a5a675,0x65a8a4,0xaddab4,0x42ae3,0x522f3]⟩
  orientation := row27688Orientation
  cuts := row27688Cuts
  tree := tree27688
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27688_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
