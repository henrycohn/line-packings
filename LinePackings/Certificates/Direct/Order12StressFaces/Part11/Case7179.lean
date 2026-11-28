module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Box13

/-! # Ordered-face row 7179

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree7179 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box7179_0) (box7179_1)) (.split (204896190859312) (box7179_2) (box7179_3))) (.split (206004498580110) (.split (205635062673177) (box7179_4) (box7179_5)) (.split (206373934487043) (box7179_6) (box7179_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box7179_8) (box7179_9)) (.split (207851678114774) (box7179_10) (box7179_11))) (.split (208959985835573) (box7179_12) (box7179_13)))

theorem tree7179_checked : tree7179.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7179_0_checked box7179_1_checked) (CoherenceTree.withAngles_split_of box7179_2_checked box7179_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7179_4_checked box7179_5_checked) (CoherenceTree.withAngles_split_of box7179_6_checked box7179_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7179_8_checked box7179_9_checked) (CoherenceTree.withAngles_split_of box7179_10_checked box7179_11_checked)) (CoherenceTree.withAngles_split_of box7179_12_checked box7179_13_checked)))

def case7179 : FaceCase 12 Order12.bounds tab12 where
  index := 7179
  code := ⟨"12 bcd,ade,afg,aghib,bjk,ckHI,cld,dlKF,dFj,eiL,eHf,gJh",12,0x214000214010100084021001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x759864,0x82dc64,0x6dde74,0x7aa274,0x147de485,0x13b3aa95,0x3e8a3,0x55cb3]⟩
  orientation := row7179Orientation
  cuts := row7179Cuts
  tree := tree7179
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
