module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Box12

/-! # Ordered-face row 11136

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11136 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box11136_0) (box11136_1)) (.split (206004498580110) (box11136_2) (.split (206373934487043) (box11136_3) (box11136_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11136_5) (box11136_6)) (.split (207851678114774) (box11136_7) (box11136_8))) (.split (208959985835573) (.split (208590549928640) (box11136_9) (box11136_10)) (.split (209329421742506) (box11136_11) (box11136_12))))

theorem tree11136_checked : tree11136.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11136_0_checked box11136_1_checked) (CoherenceTree.withAngles_split_of box11136_2_checked (CoherenceTree.withAngles_split_of box11136_3_checked box11136_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11136_5_checked box11136_6_checked) (CoherenceTree.withAngles_split_of box11136_7_checked box11136_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11136_9_checked box11136_10_checked) (CoherenceTree.withAngles_split_of box11136_11_checked box11136_12_checked))))

def case11136 : FaceCase 12 Order12.bounds tab12 where
  index := 11136
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgKL,dLj,eiG,eHlf,fkHI",12,0x4a1000214012100004041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0xa3da84,0x36483,0x4d893,0x63aa94,0x5a8a3,0x56eb3,0x5eae3,0x52cf3]⟩
  orientation := row11136Orientation
  cuts := row11136Cuts
  tree := tree11136
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
