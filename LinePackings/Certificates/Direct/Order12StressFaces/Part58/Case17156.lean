module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15

/-! # Ordered-face row 17156

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17156 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box17156_0) (box17156_1)) (.split (204896190859312) (box17156_2) (box17156_3))) (.split (206004498580110) (.split (205635062673177) (box17156_4) (box17156_5)) (.split (206373934487043) (box17156_6) (box17156_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17156_8) (box17156_9)) (.split (207851678114774) (box17156_10) (box17156_11))) (.split (208959985835573) (.split (208590549928640) (box17156_12) (box17156_13)) (.split (209329421742506) (box17156_14) (box17156_15))))

theorem tree17156_checked : tree17156.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17156_0_checked box17156_1_checked) (CoherenceTree.withAngles_split_of box17156_2_checked box17156_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17156_4_checked box17156_5_checked) (CoherenceTree.withAngles_split_of box17156_6_checked box17156_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17156_8_checked box17156_9_checked) (CoherenceTree.withAngles_split_of box17156_10_checked box17156_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17156_12_checked box17156_13_checked) (CoherenceTree.withAngles_split_of box17156_14_checked box17156_15_checked))))

def case17156 : FaceCase 12 Order12.bounds tab12 where
  index := 17156
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clJ,cJEh,cgK,dKL,dFG,eHI,eIf",12,0x81400a04002840004040408401004145,[0x8ab20406,0xd0ab8806,0x8c03,0x1c613,0x69baca16,0xafa44e16,0x86c8c25,0x79b1235,0x64d444,0x39843,0x5c9a54,0x35e53,0x125de065,0x11b2a675,0xa3da84,0xb46884,0x63aa94,0xac2e94]⟩
  orientation := row17156Orientation
  cuts := row17156Cuts
  tree := tree17156
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
