module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15

/-! # Ordered-face row 12133

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12133 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12133_0) (box12133_1)) (.split (204896190859312) (box12133_2) (box12133_3))) (.split (206004498580110) (.split (205635062673177) (box12133_4) (box12133_5)) (.split (206373934487043) (box12133_6) (box12133_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12133_8) (box12133_9)) (.split (207851678114774) (box12133_10) (box12133_11))) (.split (208959985835573) (.split (208590549928640) (box12133_12) (box12133_13)) (.split (209329421742506) (box12133_14) (box12133_15))))

theorem tree12133_checked : tree12133.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12133_0_checked box12133_1_checked) (CoherenceTree.withAngles_split_of box12133_2_checked box12133_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12133_4_checked box12133_5_checked) (CoherenceTree.withAngles_split_of box12133_6_checked box12133_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12133_8_checked box12133_9_checked) (CoherenceTree.withAngles_split_of box12133_10_checked box12133_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12133_12_checked box12133_13_checked) (CoherenceTree.withAngles_split_of box12133_14_checked box12133_15_checked))))

def case12133 : FaceCase 12 Order12.bounds tab12 where
  index := 12133
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clh,dgK,dFLj,eiL,eHf,gIJ",12,0x284000214010100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xcb45445,0xb85da55,0x105d5c65,0xfa2a275,0x28f6de486,0x27663aa96,0x4af03,0x5a713]⟩
  orientation := row12133Orientation
  cuts := row12133Cuts
  tree := tree12133
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
