module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12430Box15

/-! # Ordered-face row 12430

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12430 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12430_0) (box12430_1)) (.split (204896190859312) (box12430_2) (box12430_3))) (.split (206004498580110) (.split (205635062673177) (box12430_4) (box12430_5)) (.split (206373934487043) (box12430_6) (box12430_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12430_8) (box12430_9)) (.split (207851678114774) (box12430_10) (box12430_11))) (.split (208959985835573) (.split (208590549928640) (box12430_12) (box12430_13)) (.split (209329421742506) (box12430_14) (box12430_15))))

theorem tree12430_checked : tree12430.withAngles row12430Pattern row12430Orientation.signs row12430Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12430_0_checked box12430_1_checked) (CoherenceTree.withAngles_split_of box12430_2_checked box12430_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12430_4_checked box12430_5_checked) (CoherenceTree.withAngles_split_of box12430_6_checked box12430_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12430_8_checked box12430_9_checked) (CoherenceTree.withAngles_split_of box12430_10_checked box12430_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12430_12_checked box12430_13_checked) (CoherenceTree.withAngles_split_of box12430_14_checked box12430_15_checked))))

def case12430 : FaceCase 12 Order12.bounds tab12 where
  index := 12430
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,cJK,dKFL,dLj,eiG,eGH,fHI",12,0xa1000284012100004021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0xa36484,0x53e884,0xab9694,0x9b2a94,0x59ea3,0x3aeb3]⟩
  orientation := row12430Orientation
  cuts := row12430Cuts
  tree := tree12430
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
