module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Box15

/-! # Ordered-face row 13233

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13233 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13233_0) (box13233_1)) (.split (204896190859312) (box13233_2) (box13233_3))) (.split (206004498580110) (.split (205635062673177) (box13233_4) (box13233_5)) (.split (206373934487043) (box13233_6) (box13233_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13233_8) (box13233_9)) (.split (207851678114774) (box13233_10) (box13233_11))) (.split (208959985835573) (.split (208590549928640) (box13233_12) (box13233_13)) (.split (209329421742506) (box13233_14) (box13233_15))))

theorem tree13233_checked : tree13233.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13233_0_checked box13233_1_checked) (CoherenceTree.withAngles_split_of box13233_2_checked box13233_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13233_4_checked box13233_5_checked) (CoherenceTree.withAngles_split_of box13233_6_checked box13233_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13233_8_checked box13233_9_checked) (CoherenceTree.withAngles_split_of box13233_10_checked box13233_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13233_12_checked box13233_13_checked) (CoherenceTree.withAngles_split_of box13233_14_checked box13233_15_checked))))

def case13233 : FaceCase 12 Order12.bounds tab12 where
  index := 13233
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cJK,dKi,dhFj,eiG,eGHl,ekf",12,0x401400284012100484001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa36484,0x5a883,0x9b2a94,0x56e93,0x117d2ca5,0x17aba0b5]⟩
  orientation := row13233Orientation
  cuts := row13233Cuts
  tree := tree13233
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
