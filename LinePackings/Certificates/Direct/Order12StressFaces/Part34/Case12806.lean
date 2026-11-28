module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Box15

/-! # Ordered-face row 12806

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12806 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12806_0) (box12806_1)) (.split (204896190859312) (box12806_2) (box12806_3))) (.split (206004498580110) (.split (205635062673177) (box12806_4) (box12806_5)) (.split (206373934487043) (box12806_6) (box12806_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12806_8) (box12806_9)) (.split (207851678114774) (box12806_10) (box12806_11))) (.split (208959985835573) (.split (208590549928640) (box12806_12) (box12806_13)) (.split (209329421742506) (box12806_14) (box12806_15))))

theorem tree12806_checked : tree12806.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12806_0_checked box12806_1_checked) (CoherenceTree.withAngles_split_of box12806_2_checked box12806_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12806_4_checked box12806_5_checked) (CoherenceTree.withAngles_split_of box12806_6_checked box12806_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12806_8_checked box12806_9_checked) (CoherenceTree.withAngles_split_of box12806_10_checked box12806_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12806_12_checked box12806_13_checked) (CoherenceTree.withAngles_split_of box12806_14_checked box12806_15_checked))))

def case12806 : FaceCase 12 Order12.bounds tab12 where
  index := 12806
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cekl,cJh,dgK,dLj,eiG,eHlf,fkI",12,0x481000214012100004041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x10bd5c65,0xfa5a275,0x147b6485,0x2a883,0x55693,0x1363aa95,0x5a8a3,0x56eb3]⟩
  orientation := row12806Orientation
  cuts := row12806Cuts
  tree := tree12806
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12806_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
