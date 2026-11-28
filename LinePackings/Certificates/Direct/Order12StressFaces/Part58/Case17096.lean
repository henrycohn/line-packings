module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Box13

/-! # Ordered-face row 17096

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17096 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box17096_0) (box17096_1)) (.split (206004498580110) (.split (205635062673177) (box17096_2) (box17096_3)) (.split (206373934487043) (box17096_4) (box17096_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17096_6) (box17096_7)) (.split (207851678114774) (box17096_8) (box17096_9))) (.split (208959985835573) (.split (208590549928640) (box17096_10) (box17096_11)) (.split (209329421742506) (box17096_12) (box17096_13))))

theorem tree17096_checked : tree17096.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17096_0_checked box17096_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17096_2_checked box17096_3_checked) (CoherenceTree.withAngles_split_of box17096_4_checked box17096_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17096_6_checked box17096_7_checked) (CoherenceTree.withAngles_split_of box17096_8_checked box17096_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17096_10_checked box17096_11_checked) (CoherenceTree.withAngles_split_of box17096_12_checked box17096_13_checked))))

def case17096 : FaceCase 12 Order12.bounds tab12 where
  index := 17096
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clIJ,cJEh,cgK,dKLF,dFG,eHI,eIf",12,0x81400a04002840084040408401004145,[0x8ab20406,0xd0ab8806,0x8c03,0x1c613,0x69baca16,0xafa44e16,0x86c8c25,0x79b1235,0x64d444,0x39843,0x5c9a54,0x35e53,0x92e064,0x8aa674,0xa3da84,0xb46884,0x63aa94,0xac2e94,0x46ca3,0x5e0b3]⟩
  orientation := row17096Orientation
  cuts := row17096Cuts
  tree := tree17096
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17096_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
