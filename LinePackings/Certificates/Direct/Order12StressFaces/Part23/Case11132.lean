module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box15

/-! # Ordered-face row 11132

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11132 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11132_0) (box11132_1)) (.split (204896190859312) (box11132_2) (box11132_3))) (.split (206004498580110) (.split (205635062673177) (box11132_4) (box11132_5)) (.split (206373934487043) (box11132_6) (box11132_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11132_8) (box11132_9)) (.split (207851678114774) (box11132_10) (box11132_11))) (.split (208959985835573) (.split (208590549928640) (box11132_12) (box11132_13)) (.split (209329421742506) (box11132_14) (box11132_15))))

theorem tree11132_checked : tree11132.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11132_0_checked box11132_1_checked) (CoherenceTree.withAngles_split_of box11132_2_checked box11132_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11132_4_checked box11132_5_checked) (CoherenceTree.withAngles_split_of box11132_6_checked box11132_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11132_8_checked box11132_9_checked) (CoherenceTree.withAngles_split_of box11132_10_checked box11132_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11132_12_checked box11132_13_checked) (CoherenceTree.withAngles_split_of box11132_14_checked box11132_15_checked))))

def case11132 : FaceCase 12 Order12.bounds tab12 where
  index := 11132
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgK,dKL,eLG,eHIf,fIJ",12,0x281000a14002100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x855c64,0x7d2274,0xa3da84,0x36483,0x4d893,0x63aa94,0xb468a4,0xac2eb4]⟩
  orientation := row11132Orientation
  cuts := row11132Cuts
  tree := tree11132
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
