module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Box15

/-! # Ordered-face row 12107

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12107 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12107_0) (box12107_1)) (.split (204896190859312) (box12107_2) (box12107_3))) (.split (206004498580110) (.split (205635062673177) (box12107_4) (box12107_5)) (.split (206373934487043) (box12107_6) (box12107_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12107_8) (box12107_9)) (.split (207851678114774) (box12107_10) (box12107_11))) (.split (208959985835573) (.split (208590549928640) (box12107_12) (box12107_13)) (.split (209329421742506) (box12107_14) (box12107_15))))

theorem tree12107_checked : tree12107.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12107_0_checked box12107_1_checked) (CoherenceTree.withAngles_split_of box12107_2_checked box12107_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12107_4_checked box12107_5_checked) (CoherenceTree.withAngles_split_of box12107_6_checked box12107_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12107_8_checked box12107_9_checked) (CoherenceTree.withAngles_split_of box12107_10_checked box12107_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12107_12_checked box12107_13_checked) (CoherenceTree.withAngles_split_of box12107_14_checked box12107_15_checked))))

def case12107 : FaceCase 12 Order12.bounds tab12 where
  index := 12107
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cJl,dlK,dFj,eiGL,eLHf,gJKh",12,0xa14000214012100084001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105d5c65,0xfa2a275,0xa5e484,0x9daa94,0x5a6c3,0x4aed3,0x56ce3,0x5e8f3]⟩
  orientation := row12107Orientation
  cuts := row12107Cuts
  tree := tree12107
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
