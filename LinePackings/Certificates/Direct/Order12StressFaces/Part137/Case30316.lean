module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Box13

/-! # Ordered-face row 30316

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30316 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30316_0) (box30316_1)) (.split (204896190859312) (box30316_2) (box30316_3))) (.split (206004498580110) (.split (205635062673177) (box30316_4) (box30316_5)) (.split (206373934487043) (box30316_6) (box30316_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30316_8) (box30316_9)) (.split (207851678114774) (box30316_10) (box30316_11))) (.split (208959985835573) (box30316_12) (box30316_13)))

theorem tree30316_checked : tree30316.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30316_0_checked box30316_1_checked) (CoherenceTree.withAngles_split_of box30316_2_checked box30316_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30316_4_checked box30316_5_checked) (CoherenceTree.withAngles_split_of box30316_6_checked box30316_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30316_8_checked box30316_9_checked) (CoherenceTree.withAngles_split_of box30316_10_checked box30316_11_checked)) (CoherenceTree.withAngles_split_of box30316_12_checked box30316_13_checked)))

def case30316 : FaceCase 12 Order12.bounds tab12 where
  index := 30316
  code := ⟨"12 bcd,aef,afg,ahi,bij,bjkc,clh,dgJK,dKLe,eLHf,fHI,gIJ",12,0x284000a10008500014041000401404045,[0x228404,0x6730805,0x2440c05,0x78a4615,0x1aca14,0x56bce15,0x549024,0x4cd634,0x1968d1446,0x17585da56,0x855c64,0x7d2274,0x95e084,0x8da694,0xa3e4a4,0x9baab4,0x74ecc4,0xbc9ed4]⟩
  orientation := row30316Orientation
  cuts := row30316Cuts
  tree := tree30316
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
