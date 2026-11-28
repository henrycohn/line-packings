module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Box15

/-! # Ordered-face row 11982

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11982 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11982_0) (box11982_1)) (.split (204896190859312) (box11982_2) (box11982_3))) (.split (206004498580110) (.split (205635062673177) (box11982_4) (box11982_5)) (.split (206373934487043) (box11982_6) (box11982_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11982_8) (box11982_9)) (.split (207851678114774) (box11982_10) (box11982_11))) (.split (208959985835573) (.split (208590549928640) (box11982_12) (box11982_13)) (.split (209329421742506) (box11982_14) (box11982_15))))

theorem tree11982_checked : tree11982.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11982_0_checked box11982_1_checked) (CoherenceTree.withAngles_split_of box11982_2_checked box11982_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11982_4_checked box11982_5_checked) (CoherenceTree.withAngles_split_of box11982_6_checked box11982_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11982_8_checked box11982_9_checked) (CoherenceTree.withAngles_split_of box11982_10_checked box11982_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11982_12_checked box11982_13_checked) (CoherenceTree.withAngles_split_of box11982_14_checked box11982_15_checked))))

def case11982 : FaceCase 12 Order12.bounds tab12 where
  index := 11982
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cIl,dlKF,dFGj,eiL,eHf,gJh",12,0x214000214010100284021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x82dc64,0x7aa274,0x147de485,0x13b3aa95,0x3e8a3,0x55cb3,0xb4e2c4,0x84aed4]⟩
  orientation := row11982Orientation
  cuts := row11982Cuts
  tree := tree11982
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11982_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
