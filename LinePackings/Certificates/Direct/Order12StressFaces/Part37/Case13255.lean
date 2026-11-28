module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Box14

/-! # Ordered-face row 13255

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13255 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box13255_0) (.split (204896190859312) (box13255_1) (box13255_2))) (.split (206004498580110) (.split (205635062673177) (box13255_3) (box13255_4)) (.split (206373934487043) (box13255_5) (box13255_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13255_7) (box13255_8)) (.split (207851678114774) (box13255_9) (box13255_10))) (.split (208959985835573) (.split (208590549928640) (box13255_11) (box13255_12)) (.split (209329421742506) (box13255_13) (box13255_14))))

theorem tree13255_checked : tree13255.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13255_0_checked (CoherenceTree.withAngles_split_of box13255_1_checked box13255_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13255_3_checked box13255_4_checked) (CoherenceTree.withAngles_split_of box13255_5_checked box13255_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13255_7_checked box13255_8_checked) (CoherenceTree.withAngles_split_of box13255_9_checked box13255_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13255_11_checked box13255_12_checked) (CoherenceTree.withAngles_split_of box13255_13_checked box13255_14_checked))))

def case13255 : FaceCase 12 Order12.bounds tab12 where
  index := 13255
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cKh,dgKL,dFj,eik,ejGH,eHf",12,0x21401284010100084041000401004145,[0x8ab20406,0x6730805,0x8c03,0x1c613,0x69baca16,0x56bce15,0x8940c25,0x78cd235,0x1959c5446,0x170951a56,0x105ddc65,0xfb2a275,0x52483,0xb3e884,0x4ea93,0xabae94,0x3aac3,0x51ed3]⟩
  orientation := row13255Orientation
  cuts := row13255Cuts
  tree := tree13255
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
