module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15

/-! # Ordered-face row 11987

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11987 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11987_0) (box11987_1)) (.split (204896190859312) (box11987_2) (box11987_3))) (.split (206004498580110) (.split (205635062673177) (box11987_4) (box11987_5)) (.split (206373934487043) (box11987_6) (box11987_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11987_8) (box11987_9)) (.split (207851678114774) (box11987_10) (box11987_11))) (.split (208959985835573) (.split (208590549928640) (box11987_12) (box11987_13)) (.split (209329421742506) (box11987_14) (box11987_15))))

theorem tree11987_checked : tree11987.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11987_0_checked box11987_1_checked) (CoherenceTree.withAngles_split_of box11987_2_checked box11987_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11987_4_checked box11987_5_checked) (CoherenceTree.withAngles_split_of box11987_6_checked box11987_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11987_8_checked box11987_9_checked) (CoherenceTree.withAngles_split_of box11987_10_checked box11987_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11987_12_checked box11987_13_checked) (CoherenceTree.withAngles_split_of box11987_14_checked box11987_15_checked))))

def case11987 : FaceCase 12 Order12.bounds tab12 where
  index := 11987
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cJl,dlKF,dFj,eiG,eLHf,gKh",12,0x814000214012100084021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0x14bb6485,0x1365aa95,0x3e8a3,0x55cb3,0x56ce3,0x5e8f3]⟩
  orientation := row11987Orientation
  cuts := row11987Cuts
  tree := tree11987
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11987_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
