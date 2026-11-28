module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Box15

/-! # Ordered-face row 12272

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12272 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12272_0) (box12272_1)) (.split (204896190859312) (box12272_2) (box12272_3))) (.split (206004498580110) (.split (205635062673177) (box12272_4) (box12272_5)) (.split (206373934487043) (box12272_6) (box12272_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12272_8) (box12272_9)) (.split (207851678114774) (box12272_10) (box12272_11))) (.split (208959985835573) (.split (208590549928640) (box12272_12) (box12272_13)) (.split (209329421742506) (box12272_14) (box12272_15))))

theorem tree12272_checked : tree12272.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12272_0_checked box12272_1_checked) (CoherenceTree.withAngles_split_of box12272_2_checked box12272_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12272_4_checked box12272_5_checked) (CoherenceTree.withAngles_split_of box12272_6_checked box12272_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12272_8_checked box12272_9_checked) (CoherenceTree.withAngles_split_of box12272_10_checked box12272_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12272_12_checked box12272_13_checked) (CoherenceTree.withAngles_split_of box12272_14_checked box12272_15_checked))))

def case12272 : FaceCase 12 Order12.bounds tab12 where
  index := 12272
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJh,dgL,dFj,eiGk,ejl,fkH",12,0x421001004012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x52483,0x4ea93,0xebd66c5,0x12a59ed5]⟩
  orientation := row12272Orientation
  cuts := row12272Cuts
  tree := tree12272
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
