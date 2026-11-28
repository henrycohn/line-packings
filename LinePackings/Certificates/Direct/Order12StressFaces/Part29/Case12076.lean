module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Box15

/-! # Ordered-face row 12076

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12076 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12076_0) (box12076_1)) (.split (204896190859312) (box12076_2) (box12076_3))) (.split (206004498580110) (.split (205635062673177) (box12076_4) (box12076_5)) (.split (206373934487043) (box12076_6) (box12076_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12076_8) (box12076_9)) (.split (207851678114774) (box12076_10) (box12076_11))) (.split (208959985835573) (.split (208590549928640) (box12076_12) (box12076_13)) (.split (209329421742506) (box12076_14) (box12076_15))))

theorem tree12076_checked : tree12076.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12076_0_checked box12076_1_checked) (CoherenceTree.withAngles_split_of box12076_2_checked box12076_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12076_4_checked box12076_5_checked) (CoherenceTree.withAngles_split_of box12076_6_checked box12076_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12076_8_checked box12076_9_checked) (CoherenceTree.withAngles_split_of box12076_10_checked box12076_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12076_12_checked box12076_13_checked) (CoherenceTree.withAngles_split_of box12076_14_checked box12076_15_checked))))

def case12076 : FaceCase 12 Order12.bounds tab12 where
  index := 12076
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cIJl,dlK,dFGj,eiG,eLHf,gKh",12,0x814000214012100284001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x105d5c65,0xfa2a275,0x14bb6485,0x1365aa95,0x4e2c3,0x424d3,0x56ce3,0x5e8f3]⟩
  orientation := row12076Orientation
  cuts := row12076Cuts
  tree := tree12076
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12076_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
