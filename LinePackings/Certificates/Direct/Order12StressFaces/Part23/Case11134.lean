module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Box15

/-! # Ordered-face row 11134

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11134 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11134_0) (box11134_1)) (.split (204896190859312) (box11134_2) (box11134_3))) (.split (206004498580110) (.split (205635062673177) (box11134_4) (box11134_5)) (.split (206373934487043) (box11134_6) (box11134_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11134_8) (box11134_9)) (.split (207851678114774) (box11134_10) (box11134_11))) (.split (208959985835573) (.split (208590549928640) (box11134_12) (box11134_13)) (.split (209329421742506) (box11134_14) (box11134_15))))

theorem tree11134_checked : tree11134.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11134_0_checked box11134_1_checked) (CoherenceTree.withAngles_split_of box11134_2_checked box11134_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11134_4_checked box11134_5_checked) (CoherenceTree.withAngles_split_of box11134_6_checked box11134_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11134_8_checked box11134_9_checked) (CoherenceTree.withAngles_split_of box11134_10_checked box11134_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11134_12_checked box11134_13_checked) (CoherenceTree.withAngles_split_of box11134_14_checked box11134_15_checked))))

def case11134 : FaceCase 12 Order12.bounds tab12 where
  index := 11134
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgK,dLj,eiLG,eHf,fIJ",12,0x281000214012100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9d9445,0xbbc9a55,0x2175d5c66,0x1f455a276,0xa3da84,0x36483,0x4d893,0x63aa94,0x4af03,0x5a713]⟩
  orientation := row11134Orientation
  cuts := row11134Cuts
  tree := tree11134
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
