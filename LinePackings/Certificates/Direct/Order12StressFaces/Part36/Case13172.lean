module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box15

/-! # Ordered-face row 13172

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13172 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13172_0) (box13172_1)) (.split (204896190859312) (box13172_2) (box13172_3))) (.split (206004498580110) (.split (205635062673177) (box13172_4) (box13172_5)) (.split (206373934487043) (box13172_6) (box13172_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13172_8) (box13172_9)) (.split (207851678114774) (box13172_10) (box13172_11))) (.split (208959985835573) (.split (208590549928640) (box13172_12) (box13172_13)) (.split (209329421742506) (box13172_14) (box13172_15))))

theorem tree13172_checked : tree13172.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13172_0_checked box13172_1_checked) (CoherenceTree.withAngles_split_of box13172_2_checked box13172_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13172_4_checked box13172_5_checked) (CoherenceTree.withAngles_split_of box13172_6_checked box13172_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13172_8_checked box13172_9_checked) (CoherenceTree.withAngles_split_of box13172_10_checked box13172_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13172_12_checked box13172_13_checked) (CoherenceTree.withAngles_split_of box13172_14_checked box13172_15_checked))))

def case13172 : FaceCase 12 Order12.bounds tab12 where
  index := 13172
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clHI,cJK,dKF,dFj,eiG,eGHl,ekf",12,0x401400284012100084021000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa36484,0x5a883,0x9b2a94,0x56e93,0x7d2ca4,0xbd5cb4]⟩
  orientation := row13172Orientation
  cuts := row13172Cuts
  tree := tree13172
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
