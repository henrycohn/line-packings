module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15

/-! # Ordered-face row 12263

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12263 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12263_0) (box12263_1)) (.split (204896190859312) (box12263_2) (box12263_3))) (.split (206004498580110) (.split (205635062673177) (box12263_4) (box12263_5)) (.split (206373934487043) (box12263_6) (box12263_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12263_8) (box12263_9)) (.split (207851678114774) (box12263_10) (box12263_11))) (.split (208959985835573) (.split (208590549928640) (box12263_12) (box12263_13)) (.split (209329421742506) (box12263_14) (box12263_15))))

theorem tree12263_checked : tree12263.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12263_0_checked box12263_1_checked) (CoherenceTree.withAngles_split_of box12263_2_checked box12263_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12263_4_checked box12263_5_checked) (CoherenceTree.withAngles_split_of box12263_6_checked box12263_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12263_8_checked box12263_9_checked) (CoherenceTree.withAngles_split_of box12263_10_checked box12263_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12263_12_checked box12263_13_checked) (CoherenceTree.withAngles_split_of box12263_14_checked box12263_15_checked))))

def case12263 : FaceCase 12 Order12.bounds tab12 where
  index := 12263
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJKh,dgKL,dFj,eiG,eGHl,fkH",12,0x421000284012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0xa36484,0x9b2a94,0x3aac3,0x51ed3,0x5eae3,0x52cf3]⟩
  orientation := row12263Orientation
  cuts := row12263Cuts
  tree := tree12263
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
