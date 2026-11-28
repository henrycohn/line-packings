module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15

/-! # Ordered-face row 17457

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17457 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box17457_0) (box17457_1)) (.split (204896190859312) (box17457_2) (box17457_3))) (.split (206004498580110) (.split (205635062673177) (box17457_4) (box17457_5)) (.split (206373934487043) (box17457_6) (box17457_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17457_8) (box17457_9)) (.split (207851678114774) (box17457_10) (box17457_11))) (.split (208959985835573) (.split (208590549928640) (box17457_12) (box17457_13)) (.split (209329421742506) (box17457_14) (box17457_15))))

theorem tree17457_checked : tree17457.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17457_0_checked box17457_1_checked) (CoherenceTree.withAngles_split_of box17457_2_checked box17457_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17457_4_checked box17457_5_checked) (CoherenceTree.withAngles_split_of box17457_6_checked box17457_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17457_8_checked box17457_9_checked) (CoherenceTree.withAngles_split_of box17457_10_checked box17457_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17457_12_checked box17457_13_checked) (CoherenceTree.withAngles_split_of box17457_14_checked box17457_15_checked))))

def case17457 : FaceCase 12 Order12.bounds tab12 where
  index := 17457
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIJ,cJK,cKL,dLF,dFG,eGH,eHI",12,0xa0400284002840084000400411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x1146c8c26,0xf3655236,0x64d444,0x755844,0x5c9a54,0x6d1e54,0x92e064,0x8aa674,0xb3e884,0x546c84,0xbc1694,0xabae94]⟩
  orientation := row17457Orientation
  cuts := row17457Cuts
  tree := tree17457
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17457_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
