module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Box15

/-! # Ordered-face row 11391

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11391 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11391_0) (box11391_1)) (.split (204896190859312) (box11391_2) (box11391_3))) (.split (206004498580110) (.split (205635062673177) (box11391_4) (box11391_5)) (.split (206373934487043) (box11391_6) (box11391_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11391_8) (box11391_9)) (.split (207851678114774) (box11391_10) (box11391_11))) (.split (208959985835573) (.split (208590549928640) (box11391_12) (box11391_13)) (.split (209329421742506) (box11391_14) (box11391_15))))

theorem tree11391_checked : tree11391.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11391_0_checked box11391_1_checked) (CoherenceTree.withAngles_split_of box11391_2_checked box11391_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11391_4_checked box11391_5_checked) (CoherenceTree.withAngles_split_of box11391_6_checked box11391_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11391_8_checked box11391_9_checked) (CoherenceTree.withAngles_split_of box11391_10_checked box11391_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11391_12_checked box11391_13_checked) (CoherenceTree.withAngles_split_of box11391_14_checked box11391_15_checked))))

def case11391 : FaceCase 12 Order12.bounds tab12 where
  index := 11391
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,ckJl,dlF,dFK,eKGL,gIJ,gJh",12,0x214002840002100084021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x112ac0c26,0xf1a4d236,0xca45445,0xb855a55,0x82dc64,0x7aa274,0xa7de485,0x13b39695,0x5a6c3,0x4e8c3,0x564d3,0x4aed3]⟩
  orientation := row11391Orientation
  cuts := row11391Cuts
  tree := tree11391
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
