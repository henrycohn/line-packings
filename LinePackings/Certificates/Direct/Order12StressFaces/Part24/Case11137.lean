module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Box15

/-! # Ordered-face row 11137

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11137 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11137_0) (box11137_1)) (.split (204896190859312) (box11137_2) (box11137_3))) (.split (206004498580110) (.split (205635062673177) (box11137_4) (box11137_5)) (.split (206373934487043) (box11137_6) (box11137_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box11137_8) (box11137_9)) (.split (207851678114774) (box11137_10) (box11137_11))) (.split (208959985835573) (.split (208590549928640) (box11137_12) (box11137_13)) (.split (209329421742506) (box11137_14) (box11137_15))))

theorem tree11137_checked : tree11137.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11137_0_checked box11137_1_checked) (CoherenceTree.withAngles_split_of box11137_2_checked box11137_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11137_4_checked box11137_5_checked) (CoherenceTree.withAngles_split_of box11137_6_checked box11137_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11137_8_checked box11137_9_checked) (CoherenceTree.withAngles_split_of box11137_10_checked box11137_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11137_12_checked box11137_13_checked) (CoherenceTree.withAngles_split_of box11137_14_checked box11137_15_checked))))

def case11137 : FaceCase 12 Order12.bounds tab12 where
  index := 11137
  code := ⟨"12 bcd,ade,afg,ahib,bjGk,ckl,cJEh,dgKi,dhKL,eLG,eHIf,fIJ",12,0x281000a14002100404041008401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x112bc0c26,0xf1b4d236,0xc9d9445,0xbbc9a55,0x41c63,0x3e273,0xa3da84,0x36483,0x4d893,0x63aa94,0xb468a4,0xac2eb4,0x42ae3,0x522f3]⟩
  orientation := row11137Orientation
  cuts := row11137Cuts
  tree := tree11137
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11137_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
