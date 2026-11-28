module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15

/-! # Ordered-face row 13231

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13231 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13231_0) (box13231_1)) (.split (204896190859312) (box13231_2) (box13231_3))) (.split (206004498580110) (.split (205635062673177) (box13231_4) (box13231_5)) (.split (206373934487043) (box13231_6) (box13231_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13231_8) (box13231_9)) (.split (207851678114774) (box13231_10) (box13231_11))) (.split (208959985835573) (.split (208590549928640) (box13231_12) (box13231_13)) (.split (209329421742506) (box13231_14) (box13231_15))))

theorem tree13231_checked : tree13231.withAngles row13231Pattern row13231Orientation.signs row13231Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13231_0_checked box13231_1_checked) (CoherenceTree.withAngles_split_of box13231_2_checked box13231_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13231_4_checked box13231_5_checked) (CoherenceTree.withAngles_split_of box13231_6_checked box13231_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13231_8_checked box13231_9_checked) (CoherenceTree.withAngles_split_of box13231_10_checked box13231_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13231_12_checked box13231_13_checked) (CoherenceTree.withAngles_split_of box13231_14_checked box13231_15_checked))))

def case13231 : FaceCase 12 Order12.bounds tab12 where
  index := 13231
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cJK,dKLi,dhFj,eiG,eGH,eHf",12,0x21400284012100484001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x8beca4,0xbba0b4]⟩
  orientation := row13231Orientation
  cuts := row13231Cuts
  tree := tree13231
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
