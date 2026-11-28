module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Box12

/-! # Ordered-face row 13176

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13176 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box13176_0) (box13176_1)) (.split (206004498580110) (box13176_2) (.split (206373934487043) (box13176_3) (box13176_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13176_5) (box13176_6)) (.split (207851678114774) (box13176_7) (box13176_8))) (.split (208959985835573) (.split (208590549928640) (box13176_9) (box13176_10)) (.split (209329421742506) (box13176_11) (box13176_12))))

theorem tree13176_checked : tree13176.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13176_0_checked box13176_1_checked) (CoherenceTree.withAngles_split_of box13176_2_checked (CoherenceTree.withAngles_split_of box13176_3_checked box13176_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13176_5_checked box13176_6_checked) (CoherenceTree.withAngles_split_of box13176_7_checked box13176_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13176_9_checked box13176_10_checked) (CoherenceTree.withAngles_split_of box13176_11_checked box13176_12_checked))))

def case13176 : FaceCase 12 Order12.bounds tab12 where
  index := 13176
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clHI,cJK,dKLF,dFj,eiG,eGHl,ekHf",12,0x421400284012100084021000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa36484,0x5a883,0x9b2a94,0x56e93,0x3eca3,0x5dcb3,0x5eae3,0x52cf3]⟩
  orientation := row13176Orientation
  cuts := row13176Cuts
  tree := tree13176
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
