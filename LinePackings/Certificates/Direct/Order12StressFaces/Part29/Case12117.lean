module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15

/-! # Ordered-face row 12117

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12117 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12117_0) (box12117_1)) (.split (204896190859312) (box12117_2) (box12117_3))) (.split (206004498580110) (.split (205635062673177) (box12117_4) (box12117_5)) (.split (206373934487043) (box12117_6) (box12117_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12117_8) (box12117_9)) (.split (207851678114774) (box12117_10) (box12117_11))) (.split (208959985835573) (.split (208590549928640) (box12117_12) (box12117_13)) (.split (209329421742506) (box12117_14) (box12117_15))))

theorem tree12117_checked : tree12117.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12117_0_checked box12117_1_checked) (CoherenceTree.withAngles_split_of box12117_2_checked box12117_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12117_4_checked box12117_5_checked) (CoherenceTree.withAngles_split_of box12117_6_checked box12117_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12117_8_checked box12117_9_checked) (CoherenceTree.withAngles_split_of box12117_10_checked box12117_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12117_12_checked box12117_13_checked) (CoherenceTree.withAngles_split_of box12117_14_checked box12117_15_checked))))

def case12117 : FaceCase 12 Order12.bounds tab12 where
  index := 12117
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cJlh,dgl,dFj,eiGL,eLf,gJKh",12,0xa14000014012100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x20bad9c66,0x1f7a2a276,0xa5e484,0x9daa94,0x5a6c3,0x3acc3,0x5ded3,0x4aed3]⟩
  orientation := row12117Orientation
  cuts := row12117Cuts
  tree := tree12117
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
