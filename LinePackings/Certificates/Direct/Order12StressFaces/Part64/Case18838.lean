module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Box15

/-! # Ordered-face row 18838

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18838 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18838_0) (box18838_1)) (.split (204896190859312) (box18838_2) (box18838_3))) (.split (206004498580110) (.split (205635062673177) (box18838_4) (box18838_5)) (.split (206373934487043) (box18838_6) (box18838_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18838_8) (box18838_9)) (.split (207851678114774) (box18838_10) (box18838_11))) (.split (208959985835573) (.split (208590549928640) (box18838_12) (box18838_13)) (.split (209329421742506) (box18838_14) (box18838_15))))

theorem tree18838_checked : tree18838.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18838_0_checked box18838_1_checked) (CoherenceTree.withAngles_split_of box18838_2_checked box18838_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18838_4_checked box18838_5_checked) (CoherenceTree.withAngles_split_of box18838_6_checked box18838_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18838_8_checked box18838_9_checked) (CoherenceTree.withAngles_split_of box18838_10_checked box18838_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18838_12_checked box18838_13_checked) (CoherenceTree.withAngles_split_of box18838_14_checked box18838_15_checked))))

def case18838 : FaceCase 12 Order12.bounds tab12 where
  index := 18838
  code := ⟨"12 bcd,adef,afg,ahib,bij,bkc,cIJ,dJl,dlGe,eGHk,fjL,hKi",12,0x85000101000a100214001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0xaa49025,0x3c5234,0x99d5635,0x191bd1446,0x175b41a56,0x859c64,0x7de274,0x936084,0x8b2694,0xb566e4,0x952ef4]⟩
  orientation := row18838Orientation
  cuts := row18838Cuts
  tree := tree18838
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18838_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
