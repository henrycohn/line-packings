module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Box15

/-! # Ordered-face row 12907

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12907 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12907_0) (box12907_1)) (.split (204896190859312) (box12907_2) (box12907_3))) (.split (206004498580110) (.split (205635062673177) (box12907_4) (box12907_5)) (.split (206373934487043) (box12907_6) (box12907_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12907_8) (box12907_9)) (.split (207851678114774) (box12907_10) (box12907_11))) (.split (208959985835573) (.split (208590549928640) (box12907_12) (box12907_13)) (.split (209329421742506) (box12907_14) (box12907_15))))

theorem tree12907_checked : tree12907.withAngles row12907Pattern row12907Orientation.signs row12907Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12907_0_checked box12907_1_checked) (CoherenceTree.withAngles_split_of box12907_2_checked box12907_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12907_4_checked box12907_5_checked) (CoherenceTree.withAngles_split_of box12907_6_checked box12907_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12907_8_checked box12907_9_checked) (CoherenceTree.withAngles_split_of box12907_10_checked box12907_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12907_12_checked box12907_13_checked) (CoherenceTree.withAngles_split_of box12907_14_checked box12907_15_checked))))

def case12907 : FaceCase 12 Order12.bounds tab12 where
  index := 12907
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cel,cJK,dKLi,dhLj,eiG,eGH,fHI",12,0xa1000284012100404001000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x41c63,0x3e273,0xa36484,0xab3e885,0x1575d695,0x9b2a94,0x42ee3,0x5a2f3]⟩
  orientation := row12907Orientation
  cuts := row12907Cuts
  tree := tree12907
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
