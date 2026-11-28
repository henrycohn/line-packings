module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box15

/-! # Ordered-face row 17149

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17149 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box17149_0) (box17149_1)) (.split (204896190859312) (box17149_2) (box17149_3))) (.split (206004498580110) (.split (205635062673177) (box17149_4) (box17149_5)) (.split (206373934487043) (box17149_6) (box17149_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17149_8) (box17149_9)) (.split (207851678114774) (box17149_10) (box17149_11))) (.split (208959985835573) (.split (208590549928640) (box17149_12) (box17149_13)) (.split (209329421742506) (box17149_14) (box17149_15))))

theorem tree17149_checked : tree17149.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17149_0_checked box17149_1_checked) (CoherenceTree.withAngles_split_of box17149_2_checked box17149_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17149_4_checked box17149_5_checked) (CoherenceTree.withAngles_split_of box17149_6_checked box17149_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17149_8_checked box17149_9_checked) (CoherenceTree.withAngles_split_of box17149_10_checked box17149_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17149_12_checked box17149_13_checked) (CoherenceTree.withAngles_split_of box17149_14_checked box17149_15_checked))))

def case17149 : FaceCase 12 Order12.bounds tab12 where
  index := 17149
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clJ,cJEK,cKi,dhL,dFG,eGH,eIf",12,0x81400284002840404000408401004145,[0x8ab20406,0x6838805,0x8c03,0x1c613,0x69baca16,0x57c4e15,0x86c8c25,0x79b1235,0x64d444,0x755844,0x5c9a54,0x6d1e54,0x125de065,0x11b2a675,0x51a83,0x168be885,0x32a93,0x15742e95]⟩
  orientation := row17149Orientation
  cuts := row17149Cuts
  tree := tree17149
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
