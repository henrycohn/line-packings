module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15

/-! # Ordered-face row 12109

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12109 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12109_0) (box12109_1)) (.split (204896190859312) (box12109_2) (box12109_3))) (.split (206004498580110) (.split (205635062673177) (box12109_4) (box12109_5)) (.split (206373934487043) (box12109_6) (box12109_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12109_8) (box12109_9)) (.split (207851678114774) (box12109_10) (box12109_11))) (.split (208959985835573) (.split (208590549928640) (box12109_12) (box12109_13)) (.split (209329421742506) (box12109_14) (box12109_15))))

theorem tree12109_checked : tree12109.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12109_0_checked box12109_1_checked) (CoherenceTree.withAngles_split_of box12109_2_checked box12109_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12109_4_checked box12109_5_checked) (CoherenceTree.withAngles_split_of box12109_6_checked box12109_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12109_8_checked box12109_9_checked) (CoherenceTree.withAngles_split_of box12109_10_checked box12109_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12109_12_checked box12109_13_checked) (CoherenceTree.withAngles_split_of box12109_14_checked box12109_15_checked))))

def case12109 : FaceCase 12 Order12.bounds tab12 where
  index := 12109
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cJl,dlKi,dhFj,eiG,eLHf,gKh",12,0x814000214012100484001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0x14bb6485,0x1365aa95,0x8be8a4,0xaba0b4,0x56ce3,0x5e8f3]⟩
  orientation := row12109Orientation
  cuts := row12109Cuts
  tree := tree12109
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
