module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Box15

/-! # Ordered-face row 11968

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11968 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11968_0) (box11968_1)) (.split (204896190859312) (box11968_2) (box11968_3))) (.split (206004498580110) (.split (205635062673177) (box11968_4) (box11968_5)) (.split (206373934487043) (box11968_6) (box11968_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11968_8) (box11968_9)) (.split (207851678114774) (box11968_10) (box11968_11))) (.split (208959985835573) (.split (208590549928640) (box11968_12) (box11968_13)) (.split (209329421742506) (box11968_14) (box11968_15))))

theorem tree11968_checked : tree11968.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11968_0_checked box11968_1_checked) (CoherenceTree.withAngles_split_of box11968_2_checked box11968_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11968_4_checked box11968_5_checked) (CoherenceTree.withAngles_split_of box11968_6_checked box11968_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11968_8_checked box11968_9_checked) (CoherenceTree.withAngles_split_of box11968_10_checked box11968_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11968_12_checked box11968_13_checked) (CoherenceTree.withAngles_split_of box11968_14_checked box11968_15_checked))))

def case11968 : FaceCase 12 Order12.bounds tab12 where
  index := 11968
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cIJl,dlF,dFGj,eiG,eLf,gKh",12,0x814000014012100284021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x82dc64,0x7aa274,0x14bb6485,0x1365aa95,0x7de8a4,0xad9cb4,0x4e2c3,0x424d3]⟩
  orientation := row11968Orientation
  cuts := row11968Cuts
  tree := tree11968
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11968_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
