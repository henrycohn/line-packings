module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Box14

/-! # Ordered-face row 13257

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13257 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box13257_0) (.split (204896190859312) (box13257_1) (box13257_2))) (.split (206004498580110) (.split (205635062673177) (box13257_3) (box13257_4)) (.split (206373934487043) (box13257_5) (box13257_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13257_7) (box13257_8)) (.split (207851678114774) (box13257_9) (box13257_10))) (.split (208959985835573) (.split (208590549928640) (box13257_11) (box13257_12)) (.split (209329421742506) (box13257_13) (box13257_14))))

theorem tree13257_checked : tree13257.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13257_0_checked (CoherenceTree.withAngles_split_of box13257_1_checked box13257_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13257_3_checked box13257_4_checked) (CoherenceTree.withAngles_split_of box13257_5_checked box13257_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13257_7_checked box13257_8_checked) (CoherenceTree.withAngles_split_of box13257_9_checked box13257_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13257_11_checked box13257_12_checked) (CoherenceTree.withAngles_split_of box13257_13_checked box13257_14_checked))))

def case13257 : FaceCase 12 Order12.bounds tab12 where
  index := 13257
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clI,cKh,dgL,dFj,eik,ejGl,ekHf",12,0x421401084010100084041000401004145,[0x8ab20406,0x6730805,0x8c03,0x1c613,0x69baca16,0x56bce15,0x8940c25,0x78cd235,0x1959c5446,0x170951a56,0x105ddc65,0xfb2a275,0x52483,0x5a883,0x4ea93,0x56e93,0x75eac4,0xa59ed4]⟩
  orientation := row13257Orientation
  cuts := row13257Cuts
  tree := tree13257
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
