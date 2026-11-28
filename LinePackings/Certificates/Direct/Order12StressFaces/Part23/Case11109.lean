module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Box15

/-! # Ordered-face row 11109

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11109 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11109_0) (box11109_1)) (.split (204896190859312) (box11109_2) (box11109_3))) (.split (206004498580110) (.split (205635062673177) (box11109_4) (box11109_5)) (.split (206373934487043) (box11109_6) (box11109_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11109_8) (box11109_9)) (.split (207851678114774) (box11109_10) (box11109_11))) (.split (208959985835573) (.split (208590549928640) (box11109_12) (box11109_13)) (.split (209329421742506) (box11109_14) (box11109_15))))

theorem tree11109_checked : tree11109.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11109_0_checked box11109_1_checked) (CoherenceTree.withAngles_split_of box11109_2_checked box11109_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11109_4_checked box11109_5_checked) (CoherenceTree.withAngles_split_of box11109_6_checked box11109_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11109_8_checked box11109_9_checked) (CoherenceTree.withAngles_split_of box11109_10_checked box11109_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11109_12_checked box11109_13_checked) (CoherenceTree.withAngles_split_of box11109_14_checked box11109_15_checked))))

def case11109 : FaceCase 12 Order12.bounds tab12 where
  index := 11109
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckIl,cJEh,dgK,dFL,eLG,eHf,fIJ",12,0x281000214002100084041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x105d5c65,0xfa2a275,0xa3da84,0x36483,0x4d893,0x63aa94,0x5a2a3,0x42eb3]⟩
  orientation := row11109Orientation
  cuts := row11109Cuts
  tree := tree11109
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
