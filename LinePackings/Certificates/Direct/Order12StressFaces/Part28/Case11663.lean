module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15

/-! # Ordered-face row 11663

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11663 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11663_0) (box11663_1)) (.split (204896190859312) (box11663_2) (box11663_3))) (.split (206004498580110) (.split (205635062673177) (box11663_4) (box11663_5)) (.split (206373934487043) (box11663_6) (box11663_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11663_8) (box11663_9)) (.split (207851678114774) (box11663_10) (box11663_11))) (.split (208959985835573) (.split (208590549928640) (box11663_12) (box11663_13)) (.split (209329421742506) (box11663_14) (box11663_15))))

theorem tree11663_checked : tree11663.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11663_0_checked box11663_1_checked) (CoherenceTree.withAngles_split_of box11663_2_checked box11663_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11663_4_checked box11663_5_checked) (CoherenceTree.withAngles_split_of box11663_6_checked box11663_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11663_8_checked box11663_9_checked) (CoherenceTree.withAngles_split_of box11663_10_checked box11663_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11663_12_checked box11663_13_checked) (CoherenceTree.withAngles_split_of box11663_14_checked box11663_15_checked))))

def case11663 : FaceCase 12 Order12.bounds tab12 where
  index := 11663
  code := ⟨"12 bcd,ade,afg,ahib,bjf,cek,cIl,dlK,dKGj,eiL,fHI,gJh",12,0x214000a10010100204001000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x1547de486,0x276755696,0xb4e2c4,0x84aed4]⟩
  orientation := row11663Orientation
  cuts := row11663Cuts
  tree := tree11663
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11663_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
