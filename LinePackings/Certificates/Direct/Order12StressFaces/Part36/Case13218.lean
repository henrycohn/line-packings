module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box15

/-! # Ordered-face row 13218

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13218 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13218_0) (box13218_1)) (.split (204896190859312) (box13218_2) (box13218_3))) (.split (206004498580110) (.split (205635062673177) (box13218_4) (box13218_5)) (.split (206373934487043) (box13218_6) (box13218_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13218_8) (box13218_9)) (.split (207851678114774) (box13218_10) (box13218_11))) (.split (208959985835573) (.split (208590549928640) (box13218_12) (box13218_13)) (.split (209329421742506) (box13218_14) (box13218_15))))

theorem tree13218_checked : tree13218.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13218_0_checked box13218_1_checked) (CoherenceTree.withAngles_split_of box13218_2_checked box13218_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13218_4_checked box13218_5_checked) (CoherenceTree.withAngles_split_of box13218_6_checked box13218_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13218_8_checked box13218_9_checked) (CoherenceTree.withAngles_split_of box13218_10_checked box13218_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13218_12_checked box13218_13_checked) (CoherenceTree.withAngles_split_of box13218_14_checked box13218_15_checked))))

def case13218 : FaceCase 12 Order12.bounds tab12 where
  index := 13218
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cIJK,dKL,dFGj,eiG,eGH,eHf",12,0x21400284012100284001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105ddc65,0xfb2a275,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x4e2c3,0x424d3]⟩
  orientation := row13218Orientation
  cuts := row13218Cuts
  tree := tree13218
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
