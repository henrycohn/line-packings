module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box15

/-! # Ordered-face row 12134

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12134 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12134_0) (box12134_1)) (.split (204896190859312) (box12134_2) (box12134_3))) (.split (206004498580110) (.split (205635062673177) (box12134_4) (box12134_5)) (.split (206373934487043) (box12134_6) (box12134_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12134_8) (box12134_9)) (.split (207851678114774) (box12134_10) (box12134_11))) (.split (208959985835573) (.split (208590549928640) (box12134_12) (box12134_13)) (.split (209329421742506) (box12134_14) (box12134_15))))

theorem tree12134_checked : tree12134.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12134_0_checked box12134_1_checked) (CoherenceTree.withAngles_split_of box12134_2_checked box12134_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12134_4_checked box12134_5_checked) (CoherenceTree.withAngles_split_of box12134_6_checked box12134_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12134_8_checked box12134_9_checked) (CoherenceTree.withAngles_split_of box12134_10_checked box12134_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12134_12_checked box12134_13_checked) (CoherenceTree.withAngles_split_of box12134_14_checked box12134_15_checked))))

def case12134 : FaceCase 12 Order12.bounds tab12 where
  index := 12134
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clh,dgK,dFj,eiL,eLHf,gJK",12,0xa04000214010100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x105d5c65,0xfa2a275,0xa5e484,0x9daa94,0x756cc4,0xbd1ed4]⟩
  orientation := row12134Orientation
  cuts := row12134Cuts
  tree := tree12134
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
