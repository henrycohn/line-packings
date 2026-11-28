module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box13

/-! # Ordered-face row 30396

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30396 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box30396_0) (box30396_1)) (.split (206004498580110) (.split (205635062673177) (box30396_2) (box30396_3)) (.split (206373934487043) (box30396_4) (box30396_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30396_6) (box30396_7)) (.split (207851678114774) (box30396_8) (box30396_9))) (.split (208959985835573) (.split (208590549928640) (box30396_10) (box30396_11)) (.split (209329421742506) (box30396_12) (box30396_13))))

theorem tree30396_checked : tree30396.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30396_0_checked box30396_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30396_2_checked box30396_3_checked) (CoherenceTree.withAngles_split_of box30396_4_checked box30396_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30396_6_checked box30396_7_checked) (CoherenceTree.withAngles_split_of box30396_8_checked box30396_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30396_10_checked box30396_11_checked) (CoherenceTree.withAngles_split_of box30396_12_checked box30396_13_checked))))

def case30396 : FaceCase 12 Order12.bounds tab12 where
  index := 30396
  code := ⟨"12 bcd,aef,afg,ahij,bjkl,blIc,cIJK,dKL,dFGj,diGe,eGH,eHf",12,0x21400284012140284001000401404045,[0x228404,0xceab0806,0x2448c05,0x79a4615,0x1aca14,0xada3ce16,0x559024,0x4dd634,0x645444,0x5c1a54,0x105ddc65,0x4a063,0xfb2a275,0x46673,0xa36484,0xb3e884,0x9b2a94,0xabae94,0x4e2c3,0x424d3]⟩
  orientation := row30396Orientation
  cuts := row30396Cuts
  tree := tree30396
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
