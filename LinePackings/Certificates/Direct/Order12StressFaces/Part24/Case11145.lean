module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Box13

/-! # Ordered-face row 11145

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11145 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11145_0) (box11145_1)) (.split (204896190859312) (box11145_2) (box11145_3))) (.split (206004498580110) (.split (205635062673177) (box11145_4) (box11145_5)) (.split (206373934487043) (box11145_6) (box11145_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11145_8) (box11145_9)) (.split (207851678114774) (box11145_10) (box11145_11))) (.split (208959985835573) (box11145_12) (box11145_13)))

theorem tree11145_checked : tree11145.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11145_0_checked box11145_1_checked) (CoherenceTree.withAngles_split_of box11145_2_checked box11145_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11145_4_checked box11145_5_checked) (CoherenceTree.withAngles_split_of box11145_6_checked box11145_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11145_8_checked box11145_9_checked) (CoherenceTree.withAngles_split_of box11145_10_checked box11145_11_checked)) (CoherenceTree.withAngles_split_of box11145_12_checked box11145_13_checked)))

def case11145 : FaceCase 12 Order12.bounds tab12 where
  index := 11145
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,clEh,dgKi,dhj,eiL,eHf,fJg",12,0x205000214010100404041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x659444,0x5dda54,0x41c63,0x3e273,0xa3da84,0x6de484,0x9d9894,0x63aa94,0x2d38be8a6,0x2ae84aeb6]⟩
  orientation := row11145Orientation
  cuts := row11145Cuts
  tree := tree11145
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
