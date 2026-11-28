module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15

/-! # Ordered-face row 11133

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11133 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11133_0) (box11133_1)) (.split (204896190859312) (box11133_2) (box11133_3))) (.split (206004498580110) (.split (205635062673177) (box11133_4) (box11133_5)) (.split (206373934487043) (box11133_6) (box11133_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11133_8) (box11133_9)) (.split (207851678114774) (box11133_10) (box11133_11))) (.split (208959985835573) (.split (208590549928640) (box11133_12) (box11133_13)) (.split (209329421742506) (box11133_14) (box11133_15))))

theorem tree11133_checked : tree11133.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11133_0_checked box11133_1_checked) (CoherenceTree.withAngles_split_of box11133_2_checked box11133_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11133_4_checked box11133_5_checked) (CoherenceTree.withAngles_split_of box11133_6_checked box11133_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11133_8_checked box11133_9_checked) (CoherenceTree.withAngles_split_of box11133_10_checked box11133_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11133_12_checked box11133_13_checked) (CoherenceTree.withAngles_split_of box11133_14_checked box11133_15_checked))))

def case11133 : FaceCase 12 Order12.bounds tab12 where
  index := 11133
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgK,dLj,eiG,eHlf,fkI",12,0x481000214012100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x10bd5c65,0xfa5a275,0xa3da84,0x36483,0x4d893,0x63aa94,0x5a8a3,0x56eb3]⟩
  orientation := row11133Orientation
  cuts := row11133Cuts
  tree := tree11133
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
