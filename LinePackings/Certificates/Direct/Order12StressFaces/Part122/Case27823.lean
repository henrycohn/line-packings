module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15

/-! # Ordered-face row 27823

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27823 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27823_0) (box27823_1)) (.split (204896190859312) (box27823_2) (box27823_3))) (.split (206004498580110) (.split (205635062673177) (box27823_4) (box27823_5)) (.split (206373934487043) (box27823_6) (box27823_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27823_8) (box27823_9)) (.split (207851678114774) (box27823_10) (box27823_11))) (.split (208959985835573) (.split (208590549928640) (box27823_12) (box27823_13)) (.split (209329421742506) (box27823_14) (box27823_15))))

theorem tree27823_checked : tree27823.withAngles row27823Pattern row27823Orientation.signs row27823Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27823_0_checked box27823_1_checked) (CoherenceTree.withAngles_split_of box27823_2_checked box27823_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27823_4_checked box27823_5_checked) (CoherenceTree.withAngles_split_of box27823_6_checked box27823_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27823_8_checked box27823_9_checked) (CoherenceTree.withAngles_split_of box27823_10_checked box27823_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27823_12_checked box27823_13_checked) (CoherenceTree.withAngles_split_of box27823_14_checked box27823_15_checked))))

def case27823 : FaceCase 12 Order12.bounds tab12 where
  index := 27823
  code := ⟨"12 bcd,adef,agh,aijb,bjk,bHl,clK,cKFi,dhL,dLe,eGH,fIJg",12,0x285000284000140404020400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0xa7d1025,0x3cd234,0x9ab9635,0x755844,0x6d1e54,0x95e064,0x8da674,0x146de485,0x13b32a95,0xb45ea4,0x742eb4]⟩
  orientation := row27823Orientation
  cuts := row27823Cuts
  tree := tree27823
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27823_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
