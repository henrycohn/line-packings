module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Box15

/-! # Ordered-face row 12442

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12442 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12442_0) (box12442_1)) (.split (204896190859312) (box12442_2) (box12442_3))) (.split (206004498580110) (.split (205635062673177) (box12442_4) (box12442_5)) (.split (206373934487043) (box12442_6) (box12442_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12442_8) (box12442_9)) (.split (207851678114774) (box12442_10) (box12442_11))) (.split (208959985835573) (.split (208590549928640) (box12442_12) (box12442_13)) (.split (209329421742506) (box12442_14) (box12442_15))))

theorem tree12442_checked : tree12442.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12442_0_checked box12442_1_checked) (CoherenceTree.withAngles_split_of box12442_2_checked box12442_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12442_4_checked box12442_5_checked) (CoherenceTree.withAngles_split_of box12442_6_checked box12442_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12442_8_checked box12442_9_checked) (CoherenceTree.withAngles_split_of box12442_10_checked box12442_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12442_12_checked box12442_13_checked) (CoherenceTree.withAngles_split_of box12442_14_checked box12442_15_checked))))

def case12442 : FaceCase 12 Order12.bounds tab12 where
  index := 12442
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,clJK,dKF,dLj,eiG,eGH,fIg",12,0x85000284012100004021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x659444,0x5dda54,0x10badc65,0xf55a275,0xa36484,0x53e884,0xab9694,0x9b2a94,0x9c6cc4,0xbc24d4]⟩
  orientation := row12442Orientation
  cuts := row12442Cuts
  tree := tree12442
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12442_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
