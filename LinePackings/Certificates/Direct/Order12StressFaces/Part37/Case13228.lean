module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Box15

/-! # Ordered-face row 13228

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13228 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box13228_0) (box13228_1)) (.split (204896190859312) (box13228_2) (box13228_3))) (.split (206004498580110) (.split (205635062673177) (box13228_4) (box13228_5)) (.split (206373934487043) (box13228_6) (box13228_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13228_8) (box13228_9)) (.split (207851678114774) (box13228_10) (box13228_11))) (.split (208959985835573) (.split (208590549928640) (box13228_12) (box13228_13)) (.split (209329421742506) (box13228_14) (box13228_15))))

theorem tree13228_checked : tree13228.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13228_0_checked box13228_1_checked) (CoherenceTree.withAngles_split_of box13228_2_checked box13228_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13228_4_checked box13228_5_checked) (CoherenceTree.withAngles_split_of box13228_6_checked box13228_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13228_8_checked box13228_9_checked) (CoherenceTree.withAngles_split_of box13228_10_checked box13228_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13228_12_checked box13228_13_checked) (CoherenceTree.withAngles_split_of box13228_14_checked box13228_15_checked))))

def case13228 : FaceCase 12 Order12.bounds tab12 where
  index := 13228
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cJK,dKL,dFj,eiG,eGHl,ekHf",12,0x421400284012100084001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0xa36484,0x5a883,0x9b2a94,0x56e93,0x5eae3,0x52cf3]⟩
  orientation := row13228Orientation
  cuts := row13228Cuts
  tree := tree13228
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
