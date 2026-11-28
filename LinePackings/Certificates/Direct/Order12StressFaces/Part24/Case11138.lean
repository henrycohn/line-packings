module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box15

/-! # Ordered-face row 11138

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11138 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11138_0) (box11138_1)) (.split (204896190859312) (box11138_2) (box11138_3))) (.split (206004498580110) (.split (205635062673177) (box11138_4) (box11138_5)) (.split (206373934487043) (box11138_6) (box11138_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11138_8) (box11138_9)) (.split (207851678114774) (box11138_10) (box11138_11))) (.split (208959985835573) (.split (208590549928640) (box11138_12) (box11138_13)) (.split (209329421742506) (box11138_14) (box11138_15))))

theorem tree11138_checked : tree11138.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11138_0_checked box11138_1_checked) (CoherenceTree.withAngles_split_of box11138_2_checked box11138_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11138_4_checked box11138_5_checked) (CoherenceTree.withAngles_split_of box11138_6_checked box11138_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11138_8_checked box11138_9_checked) (CoherenceTree.withAngles_split_of box11138_10_checked box11138_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11138_12_checked box11138_13_checked) (CoherenceTree.withAngles_split_of box11138_14_checked box11138_15_checked))))

def case11138 : FaceCase 12 Order12.bounds tab12 where
  index := 11138
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgKi,dhL,eLG,eHf,fIJ",12,0x281000214002100404041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x41c63,0x3e273,0xa3da84,0x36483,0x4d893,0x63aa94,0x168be8a5,0x15742eb5]⟩
  orientation := row11138Orientation
  cuts := row11138Cuts
  tree := tree11138
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
