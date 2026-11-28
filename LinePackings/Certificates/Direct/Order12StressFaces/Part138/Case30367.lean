module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Box11

/-! # Ordered-face row 30367

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30367 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30367_0) (box30367_1)) (.split (204896190859312) (box30367_2) (box30367_3))) (.split (206004498580110) (.split (205635062673177) (box30367_4) (box30367_5)) (.split (206373934487043) (box30367_6) (box30367_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30367_8) (box30367_9)) (box30367_10)) (box30367_11))

theorem tree30367_checked : tree30367.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30367_0_checked box30367_1_checked) (CoherenceTree.withAngles_split_of box30367_2_checked box30367_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30367_4_checked box30367_5_checked) (CoherenceTree.withAngles_split_of box30367_6_checked box30367_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30367_8_checked box30367_9_checked) box30367_10_checked) box30367_11_checked))

def case30367 : FaceCase 12 Order12.bounds tab12 where
  index := 30367
  code := ⟨"12 bcd,aef,afg,ahij,bjGk,bklc,clEh,dgK,dKL,dLe,eHIf,fIJg",12,0x285000a14000140004041008401404045,[0x228404,0x6730805,0x2448c05,0x79a4615,0x1aca14,0x56bce15,0x551024,0x4d5634,0x659444,0x5dda54,0x855c64,0x95e064,0x7d2274,0x8da674,0xa3da84,0x6de484,0x9d9894,0x63aa94,0xb468a4,0xac2eb4]⟩
  orientation := row30367Orientation
  cuts := row30367Cuts
  tree := tree30367
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30367_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
