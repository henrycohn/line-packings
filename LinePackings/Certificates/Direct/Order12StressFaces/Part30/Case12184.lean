module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15

/-! # Ordered-face row 12184

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12184 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12184_0) (box12184_1)) (.split (204896190859312) (box12184_2) (box12184_3))) (.split (206004498580110) (.split (205635062673177) (box12184_4) (box12184_5)) (.split (206373934487043) (box12184_6) (box12184_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12184_8) (box12184_9)) (.split (207851678114774) (box12184_10) (box12184_11))) (.split (208959985835573) (.split (208590549928640) (box12184_12) (box12184_13)) (.split (209329421742506) (box12184_14) (box12184_15))))

theorem tree12184_checked : tree12184.withAngles row12184Pattern row12184Orientation.signs row12184Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12184_0_checked box12184_1_checked) (CoherenceTree.withAngles_split_of box12184_2_checked box12184_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12184_4_checked box12184_5_checked) (CoherenceTree.withAngles_split_of box12184_6_checked box12184_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12184_8_checked box12184_9_checked) (CoherenceTree.withAngles_split_of box12184_10_checked box12184_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12184_12_checked box12184_13_checked) (CoherenceTree.withAngles_split_of box12184_14_checked box12184_15_checked))))

def case12184 : FaceCase 12 Order12.bounds tab12 where
  index := 12184
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckl,cJh,dgKL,dLj,eiG,eHlf,fkHI",12,0x4a1000214012100004041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0x147b6485,0x1363aa95,0x5a8a3,0x56eb3,0x5eae3,0x52cf3]⟩
  orientation := row12184Orientation
  cuts := row12184Cuts
  tree := tree12184
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
