module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Box15

/-! # Ordered-face row 11654

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11654 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11654_0) (box11654_1)) (.split (204896190859312) (box11654_2) (box11654_3))) (.split (206004498580110) (.split (205635062673177) (box11654_4) (box11654_5)) (.split (206373934487043) (box11654_6) (box11654_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11654_8) (box11654_9)) (.split (207851678114774) (box11654_10) (box11654_11))) (.split (208959985835573) (.split (208590549928640) (box11654_12) (box11654_13)) (.split (209329421742506) (box11654_14) (box11654_15))))

theorem tree11654_checked : tree11654.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11654_0_checked box11654_1_checked) (CoherenceTree.withAngles_split_of box11654_2_checked box11654_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11654_4_checked box11654_5_checked) (CoherenceTree.withAngles_split_of box11654_6_checked box11654_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11654_8_checked box11654_9_checked) (CoherenceTree.withAngles_split_of box11654_10_checked box11654_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11654_12_checked box11654_13_checked) (CoherenceTree.withAngles_split_of box11654_14_checked box11654_15_checked))))

def case11654 : FaceCase 12 Order12.bounds tab12 where
  index := 11654
  code := ⟨"12 bcd,ade,afg,ahib,bjf,cek,cIJl,dlK,dKGj,eiGL,fHI,gJh",12,0x214000a10012100204001000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x1547de486,0x276755696,0x4e2c3,0x5a6c3,0x424d3,0x4aed3]⟩
  orientation := row11654Orientation
  cuts := row11654Cuts
  tree := tree11654
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
