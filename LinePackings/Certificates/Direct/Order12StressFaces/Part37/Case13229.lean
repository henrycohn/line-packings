module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Box15

/-! # Ordered-face row 13229

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13229 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13229_0) (box13229_1)) (.split (204896190859312) (box13229_2) (box13229_3))) (.split (206004498580110) (.split (205635062673177) (box13229_4) (box13229_5)) (.split (206373934487043) (box13229_6) (box13229_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13229_8) (box13229_9)) (.split (207851678114774) (box13229_10) (box13229_11))) (.split (208959985835573) (.split (208590549928640) (box13229_12) (box13229_13)) (.split (209329421742506) (box13229_14) (box13229_15))))

theorem tree13229_checked : tree13229.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13229_0_checked box13229_1_checked) (CoherenceTree.withAngles_split_of box13229_2_checked box13229_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13229_4_checked box13229_5_checked) (CoherenceTree.withAngles_split_of box13229_6_checked box13229_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13229_8_checked box13229_9_checked) (CoherenceTree.withAngles_split_of box13229_10_checked box13229_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13229_12_checked box13229_13_checked) (CoherenceTree.withAngles_split_of box13229_14_checked box13229_15_checked))))

def case13229 : FaceCase 12 Order12.bounds tab12 where
  index := 13229
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cJK,dKL,dFj,eiGk,ejGH,eHf",12,0x21401284012100084001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x52483,0xb3e884,0x4ea93,0xabae94,0x566c3,0x4a8d3]⟩
  orientation := row13229Orientation
  cuts := row13229Cuts
  tree := tree13229
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
