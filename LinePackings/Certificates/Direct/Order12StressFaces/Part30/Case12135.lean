module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Box13

/-! # Ordered-face row 12135

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12135 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12135_0) (box12135_1)) (.split (204896190859312) (box12135_2) (box12135_3))) (.split (206004498580110) (.split (205635062673177) (box12135_4) (box12135_5)) (.split (206373934487043) (box12135_6) (box12135_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12135_8) (box12135_9)) (.split (207851678114774) (box12135_10) (box12135_11))) (.split (208959985835573) (box12135_12) (box12135_13)))

theorem tree12135_checked : tree12135.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12135_0_checked box12135_1_checked) (CoherenceTree.withAngles_split_of box12135_2_checked box12135_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12135_4_checked box12135_5_checked) (CoherenceTree.withAngles_split_of box12135_6_checked box12135_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12135_8_checked box12135_9_checked) (CoherenceTree.withAngles_split_of box12135_10_checked box12135_11_checked)) (CoherenceTree.withAngles_split_of box12135_12_checked box12135_13_checked)))

def case12135 : FaceCase 12 Order12.bounds tab12 where
  index := 12135
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clh,dgKi,dhFj,eiL,eLHf,gJK",12,0xa04000214010100484041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x41c63,0x3e273,0xa5e484,0x9daa94,0x8be8a4,0xaba0b4,0x756cc4,0xbd1ed4]⟩
  orientation := row12135Orientation
  cuts := row12135Cuts
  tree := tree12135
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
