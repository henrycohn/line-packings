module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box15

/-! # Ordered-face row 12269

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12269 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12269_0) (box12269_1)) (.split (204896190859312) (box12269_2) (box12269_3))) (.split (206004498580110) (.split (205635062673177) (box12269_4) (box12269_5)) (.split (206373934487043) (box12269_6) (box12269_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12269_8) (box12269_9)) (.split (207851678114774) (box12269_10) (box12269_11))) (.split (208959985835573) (.split (208590549928640) (box12269_12) (box12269_13)) (.split (209329421742506) (box12269_14) (box12269_15))))

theorem tree12269_checked : tree12269.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12269_0_checked box12269_1_checked) (CoherenceTree.withAngles_split_of box12269_2_checked box12269_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12269_4_checked box12269_5_checked) (CoherenceTree.withAngles_split_of box12269_6_checked box12269_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12269_8_checked box12269_9_checked) (CoherenceTree.withAngles_split_of box12269_10_checked box12269_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12269_12_checked box12269_13_checked) (CoherenceTree.withAngles_split_of box12269_14_checked box12269_15_checked))))

def case12269 : FaceCase 12 Order12.bounds tab12 where
  index := 12269
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJh,dgK,dLFj,eiG,eHl,fkI",12,0x481000204012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x10bd5c65,0xfa5a275,0x147b6485,0x1363aa95,0x46ca3,0x5e0b3]⟩
  orientation := row12269Orientation
  cuts := row12269Cuts
  tree := tree12269
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12269_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
