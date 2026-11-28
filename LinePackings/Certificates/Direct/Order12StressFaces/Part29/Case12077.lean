module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15

/-! # Ordered-face row 12077

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12077 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12077_0) (box12077_1)) (.split (204896190859312) (box12077_2) (box12077_3))) (.split (206004498580110) (.split (205635062673177) (box12077_4) (box12077_5)) (.split (206373934487043) (box12077_6) (box12077_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12077_8) (box12077_9)) (.split (207851678114774) (box12077_10) (box12077_11))) (.split (208959985835573) (.split (208590549928640) (box12077_12) (box12077_13)) (.split (209329421742506) (box12077_14) (box12077_15))))

theorem tree12077_checked : tree12077.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12077_0_checked box12077_1_checked) (CoherenceTree.withAngles_split_of box12077_2_checked box12077_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12077_4_checked box12077_5_checked) (CoherenceTree.withAngles_split_of box12077_6_checked box12077_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12077_8_checked box12077_9_checked) (CoherenceTree.withAngles_split_of box12077_10_checked box12077_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12077_12_checked box12077_13_checked) (CoherenceTree.withAngles_split_of box12077_14_checked box12077_15_checked))))

def case12077 : FaceCase 12 Order12.bounds tab12 where
  index := 12077
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cIJl,dlK,dFGj,eiGL,eHf,gJh",12,0x214000214012100284001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105d5c65,0xfa2a275,0x147de485,0x13b3aa95,0x4e2c3,0x5a6c3,0x424d3,0x4aed3]⟩
  orientation := row12077Orientation
  cuts := row12077Cuts
  tree := tree12077
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12077_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
