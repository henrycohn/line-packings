module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Box13

/-! # Ordered-face row 11157

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11157 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box11157_0) (box11157_1)) (.split (206004498580110) (.split (205635062673177) (box11157_2) (box11157_3)) (.split (206373934487043) (box11157_4) (box11157_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11157_6) (box11157_7)) (.split (207851678114774) (box11157_8) (box11157_9))) (.split (208959985835573) (.split (208590549928640) (box11157_10) (box11157_11)) (.split (209329421742506) (box11157_12) (box11157_13))))

theorem tree11157_checked : tree11157.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11157_0_checked box11157_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11157_2_checked box11157_3_checked) (CoherenceTree.withAngles_split_of box11157_4_checked box11157_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11157_6_checked box11157_7_checked) (CoherenceTree.withAngles_split_of box11157_8_checked box11157_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11157_10_checked box11157_11_checked) (CoherenceTree.withAngles_split_of box11157_12_checked box11157_13_checked))))

def case11157 : FaceCase 12 Order12.bounds tab12 where
  index := 11157
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,cklI,cJEh,dgL,dLFj,eiG,elf,fkHI",12,0x4a1000014012100084041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x85dc64,0x7da274,0x14b3da85,0x36483,0x4d893,0xc75ea95,0x5a8a3,0x46ca3,0x5e0b3,0x56eb3]⟩
  orientation := row11157Orientation
  cuts := row11157Cuts
  tree := tree11157
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
