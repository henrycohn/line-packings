module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Box15

/-! # Ordered-face row 11985

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11985 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11985_0) (box11985_1)) (.split (204896190859312) (box11985_2) (box11985_3))) (.split (206004498580110) (.split (205635062673177) (box11985_4) (box11985_5)) (.split (206373934487043) (box11985_6) (box11985_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11985_8) (box11985_9)) (.split (207851678114774) (box11985_10) (box11985_11))) (.split (208959985835573) (.split (208590549928640) (box11985_12) (box11985_13)) (.split (209329421742506) (box11985_14) (box11985_15))))

theorem tree11985_checked : tree11985.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11985_0_checked box11985_1_checked) (CoherenceTree.withAngles_split_of box11985_2_checked box11985_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11985_4_checked box11985_5_checked) (CoherenceTree.withAngles_split_of box11985_6_checked box11985_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11985_8_checked box11985_9_checked) (CoherenceTree.withAngles_split_of box11985_10_checked box11985_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11985_12_checked box11985_13_checked) (CoherenceTree.withAngles_split_of box11985_14_checked box11985_15_checked))))

def case11985 : FaceCase 12 Order12.bounds tab12 where
  index := 11985
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cJl,dlF,dFj,eiGL,eLf,gJKh",12,0xa14000014012100084021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x82dc64,0x7aa274,0xa5e484,0x9daa94,0x7de8a4,0xad9cb4,0x5a6c3,0x4aed3]⟩
  orientation := row11985Orientation
  cuts := row11985Cuts
  tree := tree11985
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11985_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
