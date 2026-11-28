module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12095Box15

/-! # Ordered-face row 12095

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12095 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12095_0) (box12095_1)) (.split (204896190859312) (box12095_2) (box12095_3))) (.split (206004498580110) (.split (205635062673177) (box12095_4) (box12095_5)) (.split (206373934487043) (box12095_6) (box12095_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12095_8) (box12095_9)) (.split (207851678114774) (box12095_10) (box12095_11))) (.split (208959985835573) (.split (208590549928640) (box12095_12) (box12095_13)) (.split (209329421742506) (box12095_14) (box12095_15))))

theorem tree12095_checked : tree12095.withAngles row12095Pattern row12095Orientation.signs row12095Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12095_0_checked box12095_1_checked) (CoherenceTree.withAngles_split_of box12095_2_checked box12095_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12095_4_checked box12095_5_checked) (CoherenceTree.withAngles_split_of box12095_6_checked box12095_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12095_8_checked box12095_9_checked) (CoherenceTree.withAngles_split_of box12095_10_checked box12095_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12095_12_checked box12095_13_checked) (CoherenceTree.withAngles_split_of box12095_14_checked box12095_15_checked))))

def case12095 : FaceCase 12 Order12.bounds tab12 where
  index := 12095
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cJh,dgl,dFj,eiGL,eLf,hJK",12,0xa10000014012100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x20bad9c66,0x1f7a2a276,0xa5e484,0x9daa94,0x75a6c4,0x95ded4]⟩
  orientation := row12095Orientation
  cuts := row12095Cuts
  tree := tree12095
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12095_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
