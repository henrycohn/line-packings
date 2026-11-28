module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Box08

/-! # Ordered-face row 14461

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree14461 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box14461_0) (.split (206004498580110) (box14461_1) (box14461_2))) (.split (208221114021707) (.split (207482242207841) (box14461_3) (box14461_4)) (.split (208959985835573) (.split (208590549928640) (box14461_5) (box14461_6)) (.split (209329421742506) (box14461_7) (box14461_8))))

theorem tree14461_checked : tree14461.withAngles row14461Pattern row14461Orientation.signs row14461Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14461_0_checked (CoherenceTree.withAngles_split_of box14461_1_checked box14461_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14461_3_checked box14461_4_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14461_5_checked box14461_6_checked) (CoherenceTree.withAngles_split_of box14461_7_checked box14461_8_checked))))

def case14461 : FaceCase 12 Order12.bounds tab12 where
  index := 14461
  code := ⟨"12 bcd,ade,afg,ahijb,bjkl,clI,cJK,dKLi,dhFj,diGe,eGH,eHf",12,0x21400284012140484001000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x448c24,0x3cd234,0xc9c5445,0xb849a55,0x41c63,0x4a063,0x3e273,0x46673,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x8beca4,0xbba0b4]⟩
  orientation := row14461Orientation
  cuts := row14461Cuts
  tree := tree14461
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
