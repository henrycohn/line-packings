module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Box15

/-! # Ordered-face row 10459

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10459 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10459_0) (box10459_1)) (.split (204896190859312) (box10459_2) (box10459_3))) (.split (206004498580110) (.split (205635062673177) (box10459_4) (box10459_5)) (.split (206373934487043) (box10459_6) (box10459_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10459_8) (box10459_9)) (.split (207851678114774) (box10459_10) (box10459_11))) (.split (208959985835573) (.split (208590549928640) (box10459_12) (box10459_13)) (.split (209329421742506) (box10459_14) (box10459_15))))

theorem tree10459_checked : tree10459.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10459_0_checked box10459_1_checked) (CoherenceTree.withAngles_split_of box10459_2_checked box10459_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10459_4_checked box10459_5_checked) (CoherenceTree.withAngles_split_of box10459_6_checked box10459_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10459_8_checked box10459_9_checked) (CoherenceTree.withAngles_split_of box10459_10_checked box10459_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10459_12_checked box10459_13_checked) (CoherenceTree.withAngles_split_of box10459_14_checked box10459_15_checked))))

def case10459 : FaceCase 12 Order12.bounds tab12 where
  index := 10459
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckHl,clJ,dJKF,dLe,eGH,eHf,fIg",12,0x8500021400a100014021000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0x659444,0x5dda54,0x10badc65,0xf55a275,0x126de085,0xa3e484,0x11b32695,0x9baa94,0x3e8a3,0x55cb3]⟩
  orientation := row10459Orientation
  cuts := row10459Cuts
  tree := tree10459
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
