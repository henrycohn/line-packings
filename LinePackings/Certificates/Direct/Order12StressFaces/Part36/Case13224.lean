module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Box11

/-! # Ordered-face row 13224

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13224 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box13224_0) (.split (206004498580110) (box13224_1) (.split (206373934487043) (box13224_2) (box13224_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13224_4) (box13224_5)) (.split (207851678114774) (box13224_6) (box13224_7))) (.split (208959985835573) (.split (208590549928640) (box13224_8) (box13224_9)) (.split (209329421742506) (box13224_10) (box13224_11))))

theorem tree13224_checked : tree13224.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13224_0_checked (CoherenceTree.withAngles_split_of box13224_1_checked (CoherenceTree.withAngles_split_of box13224_2_checked box13224_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13224_4_checked box13224_5_checked) (CoherenceTree.withAngles_split_of box13224_6_checked box13224_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13224_8_checked box13224_9_checked) (CoherenceTree.withAngles_split_of box13224_10_checked box13224_11_checked))))

def case13224 : FaceCase 12 Order12.bounds tab12 where
  index := 13224
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cIK,dKL,dFGj,eik,ejGH,eHf",12,0x21401284010100284001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105ddc65,0xfb2a275,0x52483,0xb3e884,0x4ea93,0xabae94,0xace2c4,0x84a8d4]⟩
  orientation := row13224Orientation
  cuts := row13224Cuts
  tree := tree13224
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
