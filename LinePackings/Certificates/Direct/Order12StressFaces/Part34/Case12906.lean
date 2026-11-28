module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Box15

/-! # Ordered-face row 12906

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12906 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12906_0) (box12906_1)) (.split (204896190859312) (box12906_2) (box12906_3))) (.split (206004498580110) (.split (205635062673177) (box12906_4) (box12906_5)) (.split (206373934487043) (box12906_6) (box12906_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12906_8) (box12906_9)) (.split (207851678114774) (box12906_10) (box12906_11))) (.split (208959985835573) (.split (208590549928640) (box12906_12) (box12906_13)) (.split (209329421742506) (box12906_14) (box12906_15))))

theorem tree12906_checked : tree12906.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12906_0_checked box12906_1_checked) (CoherenceTree.withAngles_split_of box12906_2_checked box12906_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12906_4_checked box12906_5_checked) (CoherenceTree.withAngles_split_of box12906_6_checked box12906_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12906_8_checked box12906_9_checked) (CoherenceTree.withAngles_split_of box12906_10_checked box12906_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12906_12_checked box12906_13_checked) (CoherenceTree.withAngles_split_of box12906_14_checked box12906_15_checked))))

def case12906 : FaceCase 12 Order12.bounds tab12 where
  index := 12906
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cel,cJK,dKL,dLj,eiGk,ejGH,fHI",12,0xa1001284012100004001000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0x52483,0xab3e885,0x1575d695,0x4ea93,0x566c3,0x4a8d3]⟩
  orientation := row12906Orientation
  cuts := row12906Cuts
  tree := tree12906
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12906_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
