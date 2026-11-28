module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Box15

/-! # Ordered-face row 12129

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12129 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12129_0) (box12129_1)) (.split (204896190859312) (box12129_2) (box12129_3))) (.split (206004498580110) (.split (205635062673177) (box12129_4) (box12129_5)) (.split (206373934487043) (box12129_6) (box12129_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12129_8) (box12129_9)) (.split (207851678114774) (box12129_10) (box12129_11))) (.split (208959985835573) (.split (208590549928640) (box12129_12) (box12129_13)) (.split (209329421742506) (box12129_14) (box12129_15))))

theorem tree12129_checked : tree12129.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12129_0_checked box12129_1_checked) (CoherenceTree.withAngles_split_of box12129_2_checked box12129_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12129_4_checked box12129_5_checked) (CoherenceTree.withAngles_split_of box12129_6_checked box12129_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12129_8_checked box12129_9_checked) (CoherenceTree.withAngles_split_of box12129_10_checked box12129_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12129_12_checked box12129_13_checked) (CoherenceTree.withAngles_split_of box12129_14_checked box12129_15_checked))))

def case12129 : FaceCase 12 Order12.bounds tab12 where
  index := 12129
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clJh,dgK,dFL,eLGk,ejHf,gIJ",12,0x284001214002100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xcb45445,0xb85da55,0x105d5c65,0xfa2a275,0x52483,0x4ea93,0x7566c4,0x4ecc3,0x951ed4,0x5e4d3]⟩
  orientation := row12129Orientation
  cuts := row12129Cuts
  tree := tree12129
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
