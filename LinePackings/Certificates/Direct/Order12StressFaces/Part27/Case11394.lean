module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box15

/-! # Ordered-face row 11394

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11394 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11394_0) (box11394_1)) (.split (204896190859312) (box11394_2) (box11394_3))) (.split (206004498580110) (.split (205635062673177) (box11394_4) (box11394_5)) (.split (206373934487043) (box11394_6) (box11394_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11394_8) (box11394_9)) (.split (207851678114774) (box11394_10) (box11394_11))) (.split (208959985835573) (.split (208590549928640) (box11394_12) (box11394_13)) (.split (209329421742506) (box11394_14) (box11394_15))))

theorem tree11394_checked : tree11394.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11394_0_checked box11394_1_checked) (CoherenceTree.withAngles_split_of box11394_2_checked box11394_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11394_4_checked box11394_5_checked) (CoherenceTree.withAngles_split_of box11394_6_checked box11394_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11394_8_checked box11394_9_checked) (CoherenceTree.withAngles_split_of box11394_10_checked box11394_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11394_12_checked box11394_13_checked) (CoherenceTree.withAngles_split_of box11394_14_checked box11394_15_checked))))

def case11394 : FaceCase 12 Order12.bounds tab12 where
  index := 11394
  code := ⟨"12 bcd,ade,afg,ahib,bjf,ceHI,ckl,dlF,dFK,eKL,gIJl,gkJh",12,0x614002840000100084021000411004145,[0x4520405,0xceb30806,0x8c03,0x1c613,0x34aca15,0xadbbce16,0x112ac0c26,0xf1a4d236,0xca45445,0xb855a55,0x82dc64,0x7aa274,0xa7de485,0x13b39695,0x5a8c3,0x56ed3,0x5eb23,0x52d33]⟩
  orientation := row11394Orientation
  cuts := row11394Cuts
  tree := tree11394
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
