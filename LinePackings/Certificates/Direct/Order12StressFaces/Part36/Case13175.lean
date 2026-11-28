module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15

/-! # Ordered-face row 13175

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13175 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13175_0) (box13175_1)) (.split (204896190859312) (box13175_2) (box13175_3))) (.split (206004498580110) (.split (205635062673177) (box13175_4) (box13175_5)) (.split (206373934487043) (box13175_6) (box13175_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13175_8) (box13175_9)) (.split (207851678114774) (box13175_10) (box13175_11))) (.split (208959985835573) (.split (208590549928640) (box13175_12) (box13175_13)) (.split (209329421742506) (box13175_14) (box13175_15))))

theorem tree13175_checked : tree13175.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13175_0_checked box13175_1_checked) (CoherenceTree.withAngles_split_of box13175_2_checked box13175_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13175_4_checked box13175_5_checked) (CoherenceTree.withAngles_split_of box13175_6_checked box13175_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13175_8_checked box13175_9_checked) (CoherenceTree.withAngles_split_of box13175_10_checked box13175_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13175_12_checked box13175_13_checked) (CoherenceTree.withAngles_split_of box13175_14_checked box13175_15_checked))))

def case13175 : FaceCase 12 Order12.bounds tab12 where
  index := 13175
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clHI,cJK,dKLF,dFj,eiG,eGH,eHf",12,0x21400284012100084021000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x3eca3,0x5dcb3]⟩
  orientation := row13175Orientation
  cuts := row13175Cuts
  tree := tree13175
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
