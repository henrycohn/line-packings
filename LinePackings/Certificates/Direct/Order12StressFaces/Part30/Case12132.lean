module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Box15

/-! # Ordered-face row 12132

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12132 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12132_0) (box12132_1)) (.split (204896190859312) (box12132_2) (box12132_3))) (.split (206004498580110) (.split (205635062673177) (box12132_4) (box12132_5)) (.split (206373934487043) (box12132_6) (box12132_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12132_8) (box12132_9)) (.split (207851678114774) (box12132_10) (box12132_11))) (.split (208959985835573) (.split (208590549928640) (box12132_12) (box12132_13)) (.split (209329421742506) (box12132_14) (box12132_15))))

theorem tree12132_checked : tree12132.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12132_0_checked box12132_1_checked) (CoherenceTree.withAngles_split_of box12132_2_checked box12132_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12132_4_checked box12132_5_checked) (CoherenceTree.withAngles_split_of box12132_6_checked box12132_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12132_8_checked box12132_9_checked) (CoherenceTree.withAngles_split_of box12132_10_checked box12132_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12132_12_checked box12132_13_checked) (CoherenceTree.withAngles_split_of box12132_14_checked box12132_15_checked))))

def case12132 : FaceCase 12 Order12.bounds tab12 where
  index := 12132
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clh,dgK,dFL,eLk,ejHf,gIJ",12,0x284001214000100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xcb45445,0xb85da55,0x105d5c65,0xfa2a275,0x52483,0x4ea93,0xeacecc5,0x17951ed5]⟩
  orientation := row12132Orientation
  cuts := row12132Cuts
  tree := tree12132
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
