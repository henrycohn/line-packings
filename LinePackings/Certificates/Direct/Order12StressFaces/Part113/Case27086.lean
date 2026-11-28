module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Box15

/-! # Ordered-face row 27086

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27086 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27086_0) (box27086_1)) (.split (204896190859312) (box27086_2) (box27086_3))) (.split (206004498580110) (.split (205635062673177) (box27086_4) (box27086_5)) (.split (206373934487043) (box27086_6) (box27086_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27086_8) (box27086_9)) (.split (207851678114774) (box27086_10) (box27086_11))) (.split (208959985835573) (.split (208590549928640) (box27086_12) (box27086_13)) (.split (209329421742506) (box27086_14) (box27086_15))))

theorem tree27086_checked : tree27086.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27086_0_checked box27086_1_checked) (CoherenceTree.withAngles_split_of box27086_2_checked box27086_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27086_4_checked box27086_5_checked) (CoherenceTree.withAngles_split_of box27086_6_checked box27086_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27086_8_checked box27086_9_checked) (CoherenceTree.withAngles_split_of box27086_10_checked box27086_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27086_12_checked box27086_13_checked) (CoherenceTree.withAngles_split_of box27086_14_checked box27086_15_checked))))

def case27086 : FaceCase 12 Order12.bounds tab12 where
  index := 27086
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bHl,clJK,cKFi,dhj,eiLG,eGH,fJg",12,0x205000284012100404020400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0x755844,0x6d1e54,0x44a064,0x8cd274,0xa36484,0x9b2a94,0x169c5ea5,0xe84aeb5,0x4ecc3,0x5e4d3]⟩
  orientation := row27086Orientation
  cuts := row27086Cuts
  tree := tree27086
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27086_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
