module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Box15

/-! # Ordered-face row 11395

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11395 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11395_0) (box11395_1)) (.split (204896190859312) (box11395_2) (box11395_3))) (.split (206004498580110) (.split (205635062673177) (box11395_4) (box11395_5)) (.split (206373934487043) (box11395_6) (box11395_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11395_8) (box11395_9)) (.split (207851678114774) (box11395_10) (box11395_11))) (.split (208959985835573) (.split (208590549928640) (box11395_12) (box11395_13)) (.split (209329421742506) (box11395_14) (box11395_15))))

theorem tree11395_checked : tree11395.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11395_0_checked box11395_1_checked) (CoherenceTree.withAngles_split_of box11395_2_checked box11395_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11395_4_checked box11395_5_checked) (CoherenceTree.withAngles_split_of box11395_6_checked box11395_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11395_8_checked box11395_9_checked) (CoherenceTree.withAngles_split_of box11395_10_checked box11395_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11395_12_checked box11395_13_checked) (CoherenceTree.withAngles_split_of box11395_14_checked box11395_15_checked))))

def case11395 : FaceCase 12 Order12.bounds tab12 where
  index := 11395
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,ckl,dlFi,dhFK,eKL,gIJ,gJh",12,0x214002840000100484021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x112ac0c26,0xf1a4d236,0xca45445,0xb855a55,0x41c63,0x3e273,0xa7de485,0x13b39695,0x45ea3,0x3a0b3,0xb4e8c4,0xacaed4]⟩
  orientation := row11395Orientation
  cuts := row11395Cuts
  tree := tree11395
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11395_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
