module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box15

/-! # Ordered-face row 12268

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12268 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12268_0) (box12268_1)) (.split (204896190859312) (box12268_2) (box12268_3))) (.split (206004498580110) (.split (205635062673177) (box12268_4) (box12268_5)) (.split (206373934487043) (box12268_6) (box12268_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12268_8) (box12268_9)) (.split (207851678114774) (box12268_10) (box12268_11))) (.split (208959985835573) (.split (208590549928640) (box12268_12) (box12268_13)) (.split (209329421742506) (box12268_14) (box12268_15))))

theorem tree12268_checked : tree12268.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12268_0_checked box12268_1_checked) (CoherenceTree.withAngles_split_of box12268_2_checked box12268_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12268_4_checked box12268_5_checked) (CoherenceTree.withAngles_split_of box12268_6_checked box12268_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12268_8_checked box12268_9_checked) (CoherenceTree.withAngles_split_of box12268_10_checked box12268_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12268_12_checked box12268_13_checked) (CoherenceTree.withAngles_split_of box12268_14_checked box12268_15_checked))))

def case12268 : FaceCase 12 Order12.bounds tab12 where
  index := 12268
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJKh,dgL,dLFj,eiG,eGl,fkHI",12,0x4a1000084012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x85dc64,0x7da274,0xa36484,0x9b2a94,0x46ca3,0x5e0b3,0x75eac4,0xa59ed4]⟩
  orientation := row12268Orientation
  cuts := row12268Cuts
  tree := tree12268
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
