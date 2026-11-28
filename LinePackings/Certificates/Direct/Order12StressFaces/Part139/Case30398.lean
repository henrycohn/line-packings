module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Box12

/-! # Ordered-face row 30398

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30398 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box30398_0) (box30398_1)) (.split (206004498580110) (box30398_2) (.split (206373934487043) (box30398_3) (box30398_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30398_5) (box30398_6)) (.split (207851678114774) (box30398_7) (box30398_8))) (.split (208959985835573) (.split (208590549928640) (box30398_9) (box30398_10)) (.split (209329421742506) (box30398_11) (box30398_12))))

theorem tree30398_checked : tree30398.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30398_0_checked box30398_1_checked) (CoherenceTree.withAngles_split_of box30398_2_checked (CoherenceTree.withAngles_split_of box30398_3_checked box30398_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30398_5_checked box30398_6_checked) (CoherenceTree.withAngles_split_of box30398_7_checked box30398_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30398_9_checked box30398_10_checked) (CoherenceTree.withAngles_split_of box30398_11_checked box30398_12_checked))))

def case30398 : FaceCase 12 Order12.bounds tab12 where
  index := 30398
  code := ⟨"12 bcd,aef,afg,ahij,bjkl,blIc,cJK,dKLi,dhFj,diGe,eGH,eHf",12,0x21400284012140484001000401404045,[0x228404,0xceab0806,0x2448c05,0x79a4615,0x1aca14,0xada3ce16,0x559024,0x4dd634,0xc9c5445,0xb849a55,0x41c63,0x4a063,0x3e273,0x46673,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x8beca4,0xbba0b4]⟩
  orientation := row30398Orientation
  cuts := row30398Cuts
  tree := tree30398
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
