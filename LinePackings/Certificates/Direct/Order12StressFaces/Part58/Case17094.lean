module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Box11

/-! # Ordered-face row 17094

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17094 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17094_0) (.split (206004498580110) (box17094_1) (.split (206373934487043) (box17094_2) (box17094_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17094_4) (box17094_5)) (.split (207851678114774) (box17094_6) (box17094_7))) (.split (208959985835573) (.split (208590549928640) (box17094_8) (box17094_9)) (.split (209329421742506) (box17094_10) (box17094_11))))

theorem tree17094_checked : tree17094.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17094_0_checked (CoherenceTree.withAngles_split_of box17094_1_checked (CoherenceTree.withAngles_split_of box17094_2_checked box17094_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17094_4_checked box17094_5_checked) (CoherenceTree.withAngles_split_of box17094_6_checked box17094_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17094_8_checked box17094_9_checked) (CoherenceTree.withAngles_split_of box17094_10_checked box17094_11_checked))))

def case17094 : FaceCase 12 Order12.bounds tab12 where
  index := 17094
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clIJ,cJEh,cgK,dKF,dFG,eHIl,ekf",12,0x401400a04002840084040408401004145,[0x8ab20406,0xd0ab8806,0x8c03,0x1c613,0x69baca16,0xafa44e16,0x86c8c25,0x79b1235,0x64d444,0x39843,0x5c9a54,0x35e53,0x92e064,0x8aa674,0xa3da84,0x5a883,0x63aa94,0x56e93,0x8d2ca4,0xbd60b4]⟩
  orientation := row17094Orientation
  cuts := row17094Cuts
  tree := tree17094
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17094_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
