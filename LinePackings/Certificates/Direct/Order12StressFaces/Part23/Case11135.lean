module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Box15

/-! # Ordered-face row 11135

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11135 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11135_0) (box11135_1)) (.split (204896190859312) (box11135_2) (box11135_3))) (.split (206004498580110) (.split (205635062673177) (box11135_4) (box11135_5)) (.split (206373934487043) (box11135_6) (box11135_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11135_8) (box11135_9)) (.split (207851678114774) (box11135_10) (box11135_11))) (.split (208959985835573) (.split (208590549928640) (box11135_12) (box11135_13)) (.split (209329421742506) (box11135_14) (box11135_15))))

theorem tree11135_checked : tree11135.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11135_0_checked box11135_1_checked) (CoherenceTree.withAngles_split_of box11135_2_checked box11135_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11135_4_checked box11135_5_checked) (CoherenceTree.withAngles_split_of box11135_6_checked box11135_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11135_8_checked box11135_9_checked) (CoherenceTree.withAngles_split_of box11135_10_checked box11135_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11135_12_checked box11135_13_checked) (CoherenceTree.withAngles_split_of box11135_14_checked box11135_15_checked))))

def case11135 : FaceCase 12 Order12.bounds tab12 where
  index := 11135
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgKL,dLj,eiG,eHf,fHI",12,0xa1000214012100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0xa3da84,0x36483,0x4d893,0x63aa94,0xb3e8a4,0xabaeb4]⟩
  orientation := row11135Orientation
  cuts := row11135Cuts
  tree := tree11135
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
