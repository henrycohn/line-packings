module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Box15

/-! # Ordered-face row 11144

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11144 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11144_0) (box11144_1)) (.split (204896190859312) (box11144_2) (box11144_3))) (.split (206004498580110) (.split (205635062673177) (box11144_4) (box11144_5)) (.split (206373934487043) (box11144_6) (box11144_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11144_8) (box11144_9)) (.split (207851678114774) (box11144_10) (box11144_11))) (.split (208959985835573) (.split (208590549928640) (box11144_12) (box11144_13)) (.split (209329421742506) (box11144_14) (box11144_15))))

theorem tree11144_checked : tree11144.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11144_0_checked box11144_1_checked) (CoherenceTree.withAngles_split_of box11144_2_checked box11144_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11144_4_checked box11144_5_checked) (CoherenceTree.withAngles_split_of box11144_6_checked box11144_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11144_8_checked box11144_9_checked) (CoherenceTree.withAngles_split_of box11144_10_checked box11144_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11144_12_checked box11144_13_checked) (CoherenceTree.withAngles_split_of box11144_14_checked box11144_15_checked))))

def case11144 : FaceCase 12 Order12.bounds tab12 where
  index := 11144
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,clEh,dgK,dLj,eiL,eHf,fIJg",12,0x285000214010100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0xa3da84,0x6de484,0x9d9894,0x63aa94,0x4af03,0x5a713]⟩
  orientation := row11144Orientation
  cuts := row11144Cuts
  tree := tree11144
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
