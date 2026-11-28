module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15

/-! # Ordered-face row 14881

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree14881 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box14881_0) (box14881_1)) (.split (204896190859312) (box14881_2) (box14881_3))) (.split (206004498580110) (.split (205635062673177) (box14881_4) (box14881_5)) (.split (206373934487043) (box14881_6) (box14881_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box14881_8) (box14881_9)) (.split (207851678114774) (box14881_10) (box14881_11))) (.split (208959985835573) (.split (208590549928640) (box14881_12) (box14881_13)) (.split (209329421742506) (box14881_14) (box14881_15))))

theorem tree14881_checked : tree14881.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14881_0_checked box14881_1_checked) (CoherenceTree.withAngles_split_of box14881_2_checked box14881_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14881_4_checked box14881_5_checked) (CoherenceTree.withAngles_split_of box14881_6_checked box14881_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14881_8_checked box14881_9_checked) (CoherenceTree.withAngles_split_of box14881_10_checked box14881_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14881_12_checked box14881_13_checked) (CoherenceTree.withAngles_split_of box14881_14_checked box14881_15_checked))))

def case14881 : FaceCase 12 Order12.bounds tab12 where
  index := 14881
  code := ⟨"12 bcd,ade,afg,ahijb,bkl,clI,cKh,dgL,dLFj,dik,ejG,eHIf",12,0xa1401084010040084041000401004145,[0x8ab20406,0x6730805,0x8c03,0x1c613,0x69baca16,0x56bce15,0x8a48c25,0x79d5235,0x1959c5446,0x170951a56,0x85dc64,0x4a063,0x7da274,0x46673,0x167b6885,0x1563ae95,0x46ca3,0x5e0b3]⟩
  orientation := row14881Orientation
  cuts := row14881Cuts
  tree := tree14881
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
