module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15

/-! # Ordered-face row 11439

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11439 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11439_0) (box11439_1)) (.split (204896190859312) (box11439_2) (box11439_3))) (.split (206004498580110) (.split (205635062673177) (box11439_4) (box11439_5)) (.split (206373934487043) (box11439_6) (box11439_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11439_8) (box11439_9)) (.split (207851678114774) (box11439_10) (box11439_11))) (.split (208959985835573) (.split (208590549928640) (box11439_12) (box11439_13)) (.split (209329421742506) (box11439_14) (box11439_15))))

theorem tree11439_checked : tree11439.withAngles row11439Pattern row11439Orientation.signs row11439Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11439_0_checked box11439_1_checked) (CoherenceTree.withAngles_split_of box11439_2_checked box11439_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11439_4_checked box11439_5_checked) (CoherenceTree.withAngles_split_of box11439_6_checked box11439_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11439_8_checked box11439_9_checked) (CoherenceTree.withAngles_split_of box11439_10_checked box11439_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11439_12_checked box11439_13_checked) (CoherenceTree.withAngles_split_of box11439_14_checked box11439_15_checked))))

def case11439 : FaceCase 12 Order12.bounds tab12 where
  index := 11439
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHk,ckl,dlF,dKj,eiL,fIg,gJh",12,0x214000850010100004021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x8940c25,0x78cd235,0x651444,0x5d5a54,0x10aadc65,0xf552275,0xa7de485,0x13b39695,0x169c68c5,0x1584aed5]⟩
  orientation := row11439Orientation
  cuts := row11439Cuts
  tree := tree11439
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
