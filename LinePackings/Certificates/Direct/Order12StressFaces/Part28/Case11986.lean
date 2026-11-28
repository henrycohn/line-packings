module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box15

/-! # Ordered-face row 11986

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11986 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11986_0) (box11986_1)) (.split (204896190859312) (box11986_2) (box11986_3))) (.split (206004498580110) (.split (205635062673177) (box11986_4) (box11986_5)) (.split (206373934487043) (box11986_6) (box11986_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11986_8) (box11986_9)) (.split (207851678114774) (box11986_10) (box11986_11))) (.split (208959985835573) (.split (208590549928640) (box11986_12) (box11986_13)) (.split (209329421742506) (box11986_14) (box11986_15))))

theorem tree11986_checked : tree11986.withAngles row11986Pattern row11986Orientation.signs row11986Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11986_0_checked box11986_1_checked) (CoherenceTree.withAngles_split_of box11986_2_checked box11986_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11986_4_checked box11986_5_checked) (CoherenceTree.withAngles_split_of box11986_6_checked box11986_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11986_8_checked box11986_9_checked) (CoherenceTree.withAngles_split_of box11986_10_checked box11986_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11986_12_checked box11986_13_checked) (CoherenceTree.withAngles_split_of box11986_14_checked box11986_15_checked))))

def case11986 : FaceCase 12 Order12.bounds tab12 where
  index := 11986
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cJl,dlFi,dhFj,eiG,eLf,gKh",12,0x814000014012100484021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0x14bb6485,0x1365aa95,0x45ea3,0x7de8a4,0xad9cb4,0x3a0b3]⟩
  orientation := row11986Orientation
  cuts := row11986Cuts
  tree := tree11986
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11986_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
