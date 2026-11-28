module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box15

/-! # Ordered-face row 12266

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12266 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12266_0) (box12266_1)) (.split (204896190859312) (box12266_2) (box12266_3))) (.split (206004498580110) (.split (205635062673177) (box12266_4) (box12266_5)) (.split (206373934487043) (box12266_6) (box12266_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12266_8) (box12266_9)) (.split (207851678114774) (box12266_10) (box12266_11))) (.split (208959985835573) (.split (208590549928640) (box12266_12) (box12266_13)) (.split (209329421742506) (box12266_14) (box12266_15))))

theorem tree12266_checked : tree12266.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12266_0_checked box12266_1_checked) (CoherenceTree.withAngles_split_of box12266_2_checked box12266_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12266_4_checked box12266_5_checked) (CoherenceTree.withAngles_split_of box12266_6_checked box12266_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12266_8_checked box12266_9_checked) (CoherenceTree.withAngles_split_of box12266_10_checked box12266_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12266_12_checked box12266_13_checked) (CoherenceTree.withAngles_split_of box12266_14_checked box12266_15_checked))))

def case12266 : FaceCase 12 Order12.bounds tab12 where
  index := 12266
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJKh,dgL,dFj,eiG,eGl,fkH",12,0x421000084012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0xa36484,0x9b2a94,0x75eac4,0xa59ed4]⟩
  orientation := row12266Orientation
  cuts := row12266Cuts
  tree := tree12266
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
