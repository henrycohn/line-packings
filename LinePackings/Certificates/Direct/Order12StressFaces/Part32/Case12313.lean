module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Box15

/-! # Ordered-face row 12313

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12313 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12313_0) (box12313_1)) (.split (204896190859312) (box12313_2) (box12313_3))) (.split (206004498580110) (.split (205635062673177) (box12313_4) (box12313_5)) (.split (206373934487043) (box12313_6) (box12313_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12313_8) (box12313_9)) (.split (207851678114774) (box12313_10) (box12313_11))) (.split (208959985835573) (.split (208590549928640) (box12313_12) (box12313_13)) (.split (209329421742506) (box12313_14) (box12313_15))))

theorem tree12313_checked : tree12313.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12313_0_checked box12313_1_checked) (CoherenceTree.withAngles_split_of box12313_2_checked box12313_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12313_4_checked box12313_5_checked) (CoherenceTree.withAngles_split_of box12313_6_checked box12313_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12313_8_checked box12313_9_checked) (CoherenceTree.withAngles_split_of box12313_10_checked box12313_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12313_12_checked box12313_13_checked) (CoherenceTree.withAngles_split_of box12313_14_checked box12313_15_checked))))

def case12313 : FaceCase 12 Order12.bounds tab12 where
  index := 12313
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clJ,cJKh,dgL,dLj,eiFG,eGl,fkHI",12,0x4a1000084012900004041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0x64d444,0x5c9a54,0x85dc64,0x7da274,0xa36484,0x9b2a94,0x9c6ca4,0xbc24b4,0x75eac4,0xa59ed4]⟩
  orientation := row12313Orientation
  cuts := row12313Cuts
  tree := tree12313
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
