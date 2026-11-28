module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Box15

/-! # Ordered-face row 27084

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27084 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27084_0) (box27084_1)) (.split (204896190859312) (box27084_2) (box27084_3))) (.split (206004498580110) (.split (205635062673177) (box27084_4) (box27084_5)) (.split (206373934487043) (box27084_6) (box27084_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27084_8) (box27084_9)) (.split (207851678114774) (box27084_10) (box27084_11))) (.split (208959985835573) (.split (208590549928640) (box27084_12) (box27084_13)) (.split (209329421742506) (box27084_14) (box27084_15))))

theorem tree27084_checked : tree27084.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27084_0_checked box27084_1_checked) (CoherenceTree.withAngles_split_of box27084_2_checked box27084_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27084_4_checked box27084_5_checked) (CoherenceTree.withAngles_split_of box27084_6_checked box27084_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27084_8_checked box27084_9_checked) (CoherenceTree.withAngles_split_of box27084_10_checked box27084_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27084_12_checked box27084_13_checked) (CoherenceTree.withAngles_split_of box27084_14_checked box27084_15_checked))))

def case27084 : FaceCase 12 Order12.bounds tab12 where
  index := 27084
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bHl,clJK,cKFi,dhLj,eiG,eGH,fIg",12,0x85000284012100404020400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0x755844,0x6d1e54,0x44a064,0x8cd274,0xa36484,0x9b2a94,0xb45ea4,0x742eb4,0x9c6cc4,0xbc24d4]⟩
  orientation := row27084Orientation
  cuts := row27084Cuts
  tree := tree27084
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27084_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
