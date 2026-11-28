module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box15

/-! # Ordered-face row 11434

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11434 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11434_0) (box11434_1)) (.split (204896190859312) (box11434_2) (box11434_3))) (.split (206004498580110) (.split (205635062673177) (box11434_4) (box11434_5)) (.split (206373934487043) (box11434_6) (box11434_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11434_8) (box11434_9)) (.split (207851678114774) (box11434_10) (box11434_11))) (.split (208959985835573) (.split (208590549928640) (box11434_12) (box11434_13)) (.split (209329421742506) (box11434_14) (box11434_15))))

theorem tree11434_checked : tree11434.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11434_0_checked box11434_1_checked) (CoherenceTree.withAngles_split_of box11434_2_checked box11434_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11434_4_checked box11434_5_checked) (CoherenceTree.withAngles_split_of box11434_6_checked box11434_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11434_8_checked box11434_9_checked) (CoherenceTree.withAngles_split_of box11434_10_checked box11434_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11434_12_checked box11434_13_checked) (CoherenceTree.withAngles_split_of box11434_14_checked box11434_15_checked))))

def case11434 : FaceCase 12 Order12.bounds tab12 where
  index := 11434
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHk,ckJl,dlF,dKj,eiGL,fIg,gJh",12,0x214000850012100004021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x10aadc65,0xf552275,0xa7de485,0x13b39695,0x5a6c3,0x9c68c4,0xac24d4,0x4aed3]⟩
  orientation := row11434Orientation
  cuts := row11434Cuts
  tree := tree11434
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
