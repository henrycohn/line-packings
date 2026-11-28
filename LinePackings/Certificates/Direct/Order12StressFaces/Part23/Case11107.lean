module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Box14

/-! # Ordered-face row 11107

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11107 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box11107_0) (.split (204896190859312) (box11107_1) (box11107_2))) (.split (206004498580110) (.split (205635062673177) (box11107_3) (box11107_4)) (.split (206373934487043) (box11107_5) (box11107_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11107_7) (box11107_8)) (.split (207851678114774) (box11107_9) (box11107_10))) (.split (208959985835573) (.split (208590549928640) (box11107_11) (box11107_12)) (.split (209329421742506) (box11107_13) (box11107_14))))

theorem tree11107_checked : tree11107.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11107_0_checked (CoherenceTree.withAngles_split_of box11107_1_checked box11107_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11107_3_checked box11107_4_checked) (CoherenceTree.withAngles_split_of box11107_5_checked box11107_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11107_7_checked box11107_8_checked) (CoherenceTree.withAngles_split_of box11107_9_checked box11107_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11107_11_checked box11107_12_checked) (CoherenceTree.withAngles_split_of box11107_13_checked box11107_14_checked))))

def case11107 : FaceCase 12 Order12.bounds tab12 where
  index := 11107
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckI,cJEl,dli,dhFj,eiG,eLf,gKh",12,0x814000014012100484001008401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa5da84,0x36483,0x4d893,0x65aa94,0x117de8a5,0x15b3a0b5]⟩
  orientation := row11107Orientation
  cuts := row11107Cuts
  tree := tree11107
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
