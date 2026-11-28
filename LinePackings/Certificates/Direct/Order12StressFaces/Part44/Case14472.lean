module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Box12

/-! # Ordered-face row 14472

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree14472 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box14472_0) (box14472_1)) (.split (206004498580110) (box14472_2) (.split (206373934487043) (box14472_3) (box14472_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box14472_5) (box14472_6)) (.split (207851678114774) (box14472_7) (box14472_8))) (.split (208959985835573) (.split (208590549928640) (box14472_9) (box14472_10)) (.split (209329421742506) (box14472_11) (box14472_12))))

theorem tree14472_checked : tree14472.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14472_0_checked box14472_1_checked) (CoherenceTree.withAngles_split_of box14472_2_checked (CoherenceTree.withAngles_split_of box14472_3_checked box14472_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14472_5_checked box14472_6_checked) (CoherenceTree.withAngles_split_of box14472_7_checked box14472_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box14472_9_checked box14472_10_checked) (CoherenceTree.withAngles_split_of box14472_11_checked box14472_12_checked))))

def case14472 : FaceCase 12 Order12.bounds tab12 where
  index := 14472
  code := ⟨"12 bcd,ade,afg,ahijb,bjkl,clI,cKh,dgL,dFj,dike,ejG,eHf",12,0x21401084010140084041000401004145,[0x8ab20406,0x6730805,0x8c03,0x1c613,0x69baca16,0x56bce15,0x448c24,0x3cd234,0x1959c5446,0x170951a56,0x105ddc65,0x4a063,0xfb2a275,0x46673,0x52483,0x167b6885,0x4ea93,0x1563ae95]⟩
  orientation := row14472Orientation
  cuts := row14472Cuts
  tree := tree14472
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree14472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
