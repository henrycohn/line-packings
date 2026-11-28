module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15

/-! # Ordered-face row 12864

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12864 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12864_0) (box12864_1)) (.split (204896190859312) (box12864_2) (box12864_3))) (.split (206004498580110) (.split (205635062673177) (box12864_4) (box12864_5)) (.split (206373934487043) (box12864_6) (box12864_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12864_8) (box12864_9)) (.split (207851678114774) (box12864_10) (box12864_11))) (.split (208959985835573) (.split (208590549928640) (box12864_12) (box12864_13)) (.split (209329421742506) (box12864_14) (box12864_15))))

theorem tree12864_checked : tree12864.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12864_0_checked box12864_1_checked) (CoherenceTree.withAngles_split_of box12864_2_checked box12864_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12864_4_checked box12864_5_checked) (CoherenceTree.withAngles_split_of box12864_6_checked box12864_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12864_8_checked box12864_9_checked) (CoherenceTree.withAngles_split_of box12864_10_checked box12864_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12864_12_checked box12864_13_checked) (CoherenceTree.withAngles_split_of box12864_14_checked box12864_15_checked))))

def case12864 : FaceCase 12 Order12.bounds tab12 where
  index := 12864
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cekl,clJh,dgK,dLj,eiG,eHf,fIg",12,0x85000214012100004041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x8940c25,0x78cd235,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0x147b6485,0x2a883,0x55693,0x1363aa95,0x9c6cc4,0xbc24d4]⟩
  orientation := row12864Orientation
  cuts := row12864Cuts
  tree := tree12864
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12864_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
