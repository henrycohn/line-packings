module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Box15

/-! # Ordered-face row 12286

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12286 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12286_0) (box12286_1)) (.split (204896190859312) (box12286_2) (box12286_3))) (.split (206004498580110) (.split (205635062673177) (box12286_4) (box12286_5)) (.split (206373934487043) (box12286_6) (box12286_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12286_8) (box12286_9)) (.split (207851678114774) (box12286_10) (box12286_11))) (.split (208959985835573) (.split (208590549928640) (box12286_12) (box12286_13)) (.split (209329421742506) (box12286_14) (box12286_15))))

theorem tree12286_checked : tree12286.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12286_0_checked box12286_1_checked) (CoherenceTree.withAngles_split_of box12286_2_checked box12286_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12286_4_checked box12286_5_checked) (CoherenceTree.withAngles_split_of box12286_6_checked box12286_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12286_8_checked box12286_9_checked) (CoherenceTree.withAngles_split_of box12286_10_checked box12286_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12286_12_checked box12286_13_checked) (CoherenceTree.withAngles_split_of box12286_14_checked box12286_15_checked))))

def case12286 : FaceCase 12 Order12.bounds tab12 where
  index := 12286
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clIJ,cJKh,dgL,dFj,eiFG,eGl,fkH",12,0x421000084012900084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0x64d444,0x5c9a54,0x105ddc65,0xfb2a275,0xa36484,0x9b2a94,0x4e2a3,0x424b3,0x75eac4,0xa59ed4]⟩
  orientation := row12286Orientation
  cuts := row12286Cuts
  tree := tree12286
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12286_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
