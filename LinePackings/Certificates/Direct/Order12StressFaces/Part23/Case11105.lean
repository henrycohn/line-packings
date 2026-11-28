module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Box15

/-! # Ordered-face row 11105

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11105 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11105_0) (box11105_1)) (.split (204896190859312) (box11105_2) (box11105_3))) (.split (206004498580110) (.split (205635062673177) (box11105_4) (box11105_5)) (.split (206373934487043) (box11105_6) (box11105_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11105_8) (box11105_9)) (.split (207851678114774) (box11105_10) (box11105_11))) (.split (208959985835573) (.split (208590549928640) (box11105_12) (box11105_13)) (.split (209329421742506) (box11105_14) (box11105_15))))

theorem tree11105_checked : tree11105.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11105_0_checked box11105_1_checked) (CoherenceTree.withAngles_split_of box11105_2_checked box11105_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11105_4_checked box11105_5_checked) (CoherenceTree.withAngles_split_of box11105_6_checked box11105_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11105_8_checked box11105_9_checked) (CoherenceTree.withAngles_split_of box11105_10_checked box11105_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11105_12_checked box11105_13_checked) (CoherenceTree.withAngles_split_of box11105_14_checked box11105_15_checked))))

def case11105 : FaceCase 12 Order12.bounds tab12 where
  index := 11105
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckI,cJEl,dlK,dFj,eiG,eLHf,gKh",12,0x814000214012100084001008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105d5c65,0xfa2a275,0xa5da84,0x36483,0x4d893,0x65aa94,0x56ce3,0x5e8f3]⟩
  orientation := row11105Orientation
  cuts := row11105Cuts
  tree := tree11105
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
