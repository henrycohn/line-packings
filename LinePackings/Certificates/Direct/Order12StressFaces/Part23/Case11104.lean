module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15

/-! # Ordered-face row 11104

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11104 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11104_0) (box11104_1)) (.split (204896190859312) (box11104_2) (box11104_3))) (.split (206004498580110) (.split (205635062673177) (box11104_4) (box11104_5)) (.split (206373934487043) (box11104_6) (box11104_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11104_8) (box11104_9)) (.split (207851678114774) (box11104_10) (box11104_11))) (.split (208959985835573) (.split (208590549928640) (box11104_12) (box11104_13)) (.split (209329421742506) (box11104_14) (box11104_15))))

theorem tree11104_checked : tree11104.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11104_0_checked box11104_1_checked) (CoherenceTree.withAngles_split_of box11104_2_checked box11104_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11104_4_checked box11104_5_checked) (CoherenceTree.withAngles_split_of box11104_6_checked box11104_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11104_8_checked box11104_9_checked) (CoherenceTree.withAngles_split_of box11104_10_checked box11104_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11104_12_checked box11104_13_checked) (CoherenceTree.withAngles_split_of box11104_14_checked box11104_15_checked))))

def case11104 : FaceCase 12 Order12.bounds tab12 where
  index := 11104
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckI,cJEh,dgl,dlFj,eiG,eLf,hKi",12,0x850000014012100084041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x859c64,0x7de274,0x14bbda85,0x36483,0x4d893,0xc75aa95,0x8de8a4,0xada0b4]⟩
  orientation := row11104Orientation
  cuts := row11104Cuts
  tree := tree11104
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
