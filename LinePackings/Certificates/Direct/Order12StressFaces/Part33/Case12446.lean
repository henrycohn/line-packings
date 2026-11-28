module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Box15

/-! # Ordered-face row 12446

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12446 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12446_0) (box12446_1)) (.split (204896190859312) (box12446_2) (box12446_3))) (.split (206004498580110) (.split (205635062673177) (box12446_4) (box12446_5)) (.split (206373934487043) (box12446_6) (box12446_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12446_8) (box12446_9)) (.split (207851678114774) (box12446_10) (box12446_11))) (.split (208959985835573) (.split (208590549928640) (box12446_12) (box12446_13)) (.split (209329421742506) (box12446_14) (box12446_15))))

theorem tree12446_checked : tree12446.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12446_0_checked box12446_1_checked) (CoherenceTree.withAngles_split_of box12446_2_checked box12446_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12446_4_checked box12446_5_checked) (CoherenceTree.withAngles_split_of box12446_6_checked box12446_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12446_8_checked box12446_9_checked) (CoherenceTree.withAngles_split_of box12446_10_checked box12446_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12446_12_checked box12446_13_checked) (CoherenceTree.withAngles_split_of box12446_14_checked box12446_15_checked))))

def case12446 : FaceCase 12 Order12.bounds tab12 where
  index := 12446
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,clK,dKF,dLj,eik,ejGH,fIg",12,0x85001284010100004021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x659444,0x5dda54,0x10badc65,0xf55a275,0x52483,0x53e884,0xab9694,0x4ea93,0x159c6cc5,0x1784a8d5]⟩
  orientation := row12446Orientation
  cuts := row12446Cuts
  tree := tree12446
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
