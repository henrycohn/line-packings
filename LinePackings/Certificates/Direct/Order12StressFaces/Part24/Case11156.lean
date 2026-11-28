module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15

/-! # Ordered-face row 11156

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11156 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11156_0) (box11156_1)) (.split (204896190859312) (box11156_2) (box11156_3))) (.split (206004498580110) (.split (205635062673177) (box11156_4) (box11156_5)) (.split (206373934487043) (box11156_6) (box11156_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11156_8) (box11156_9)) (.split (207851678114774) (box11156_10) (box11156_11))) (.split (208959985835573) (.split (208590549928640) (box11156_12) (box11156_13)) (.split (209329421742506) (box11156_14) (box11156_15))))

theorem tree11156_checked : tree11156.withAngles row11156Pattern row11156Orientation.signs row11156Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11156_0_checked box11156_1_checked) (CoherenceTree.withAngles_split_of box11156_2_checked box11156_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11156_4_checked box11156_5_checked) (CoherenceTree.withAngles_split_of box11156_6_checked box11156_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11156_8_checked box11156_9_checked) (CoherenceTree.withAngles_split_of box11156_10_checked box11156_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11156_12_checked box11156_13_checked) (CoherenceTree.withAngles_split_of box11156_14_checked box11156_15_checked))))

def case11156 : FaceCase 12 Order12.bounds tab12 where
  index := 11156
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,cklI,cJEh,dgL,dFj,eiG,elf,fkH",12,0x421000014012100084041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x14b3da85,0x36483,0x4d893,0xc75ea95,0x5a8a3,0x56eb3]⟩
  orientation := row11156Orientation
  cuts := row11156Cuts
  tree := tree11156
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
