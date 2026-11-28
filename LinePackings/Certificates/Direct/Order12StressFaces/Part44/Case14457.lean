module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15

/-! # Ordered-face row 14457

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree14457 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box14457_0) (box14457_1)) (.split (204896190859312) (box14457_2) (box14457_3))) (.split (206004498580110) (.split (205635062673177) (box14457_4) (box14457_5)) (.split (206373934487043) (box14457_6) (box14457_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box14457_8) (box14457_9)) (.split (207851678114774) (box14457_10) (box14457_11))) (.split (208959985835573) (.split (208590549928640) (box14457_12) (box14457_13)) (.split (209329421742506) (box14457_14) (box14457_15))))

theorem tree14457_checked : tree14457.withAngles row14457Pattern row14457Orientation.signs row14457Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14457_0_checked box14457_1_checked) (CoherenceTree.withAngles_split_of box14457_2_checked box14457_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14457_4_checked box14457_5_checked) (CoherenceTree.withAngles_split_of box14457_6_checked box14457_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14457_8_checked box14457_9_checked) (CoherenceTree.withAngles_split_of box14457_10_checked box14457_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14457_12_checked box14457_13_checked) (CoherenceTree.withAngles_split_of box14457_14_checked box14457_15_checked))))

def case14457 : FaceCase 12 Order12.bounds tab12 where
  index := 14457
  code := ⟨"12 bcd,ade,afg,ahijb,bjkl,clI,cJK,dKL,dFj,diGe,eGH,eHf",12,0x21400284012140084001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x448c24,0x3cd234,0xc9c5445,0xb849a55,0x105ddc65,0x4a063,0xfb2a275,0x46673,0xa36484,0xb3e884,0x9b2a94,0xabae94]⟩
  orientation := row14457Orientation
  cuts := row14457Cuts
  tree := tree14457
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14457_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
