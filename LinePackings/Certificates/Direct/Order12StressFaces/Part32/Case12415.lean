module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Box15

/-! # Ordered-face row 12415

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12415 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12415_0) (box12415_1)) (.split (204896190859312) (box12415_2) (box12415_3))) (.split (206004498580110) (.split (205635062673177) (box12415_4) (box12415_5)) (.split (206373934487043) (box12415_6) (box12415_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12415_8) (box12415_9)) (.split (207851678114774) (box12415_10) (box12415_11))) (.split (208959985835573) (.split (208590549928640) (box12415_12) (box12415_13)) (.split (209329421742506) (box12415_14) (box12415_15))))

theorem tree12415_checked : tree12415.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12415_0_checked box12415_1_checked) (CoherenceTree.withAngles_split_of box12415_2_checked box12415_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12415_4_checked box12415_5_checked) (CoherenceTree.withAngles_split_of box12415_6_checked box12415_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12415_8_checked box12415_9_checked) (CoherenceTree.withAngles_split_of box12415_10_checked box12415_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12415_12_checked box12415_13_checked) (CoherenceTree.withAngles_split_of box12415_14_checked box12415_15_checked))))

def case12415 : FaceCase 12 Order12.bounds tab12 where
  index := 12415
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHI,clK,dKF,dFL,eLk,ejGH,gIJ",12,0x284001284000100084021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x112bc0c26,0xf1b4d236,0xcb45445,0xb85da55,0x82dc64,0x7aa274,0x52483,0x53e884,0xab9694,0x4ea93,0xacecc4,0xbca8d4]⟩
  orientation := row12415Orientation
  cuts := row12415Cuts
  tree := tree12415
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
