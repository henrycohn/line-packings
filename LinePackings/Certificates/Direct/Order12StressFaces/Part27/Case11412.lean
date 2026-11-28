module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Box15

/-! # Ordered-face row 11412

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11412 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11412_0) (box11412_1)) (.split (204896190859312) (box11412_2) (box11412_3))) (.split (206004498580110) (.split (205635062673177) (box11412_4) (box11412_5)) (.split (206373934487043) (box11412_6) (box11412_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11412_8) (box11412_9)) (.split (207851678114774) (box11412_10) (box11412_11))) (.split (208959985835573) (.split (208590549928640) (box11412_12) (box11412_13)) (.split (209329421742506) (box11412_14) (box11412_15))))

theorem tree11412_checked : tree11412.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11412_0_checked box11412_1_checked) (CoherenceTree.withAngles_split_of box11412_2_checked box11412_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11412_4_checked box11412_5_checked) (CoherenceTree.withAngles_split_of box11412_6_checked box11412_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11412_8_checked box11412_9_checked) (CoherenceTree.withAngles_split_of box11412_10_checked box11412_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11412_12_checked box11412_13_checked) (CoherenceTree.withAngles_split_of box11412_14_checked box11412_15_checked))))

def case11412 : FaceCase 12 Order12.bounds tab12 where
  index := 11412
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHk,cIl,dlFK,dKGj,eiL,fHI,gJh",12,0x214000a10010100204021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0xa7de485,0x13b39695,0x51ea3,0x3aab3,0xb4e2c4,0x84aed4]⟩
  orientation := row11412Orientation
  cuts := row11412Cuts
  tree := tree11412
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
