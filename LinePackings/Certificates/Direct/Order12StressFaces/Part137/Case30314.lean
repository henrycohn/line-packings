module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Box15

/-! # Ordered-face row 30314

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30314 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30314_0) (box30314_1)) (.split (204896190859312) (box30314_2) (box30314_3))) (.split (206004498580110) (.split (205635062673177) (box30314_4) (box30314_5)) (.split (206373934487043) (box30314_6) (box30314_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30314_8) (box30314_9)) (.split (207851678114774) (box30314_10) (box30314_11))) (.split (208959985835573) (.split (208590549928640) (box30314_12) (box30314_13)) (.split (209329421742506) (box30314_14) (box30314_15))))

theorem tree30314_checked : tree30314.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30314_0_checked box30314_1_checked) (CoherenceTree.withAngles_split_of box30314_2_checked box30314_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30314_4_checked box30314_5_checked) (CoherenceTree.withAngles_split_of box30314_6_checked box30314_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30314_8_checked box30314_9_checked) (CoherenceTree.withAngles_split_of box30314_10_checked box30314_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30314_12_checked box30314_13_checked) (CoherenceTree.withAngles_split_of box30314_14_checked box30314_15_checked))))

def case30314 : FaceCase 12 Order12.bounds tab12 where
  index := 30314
  code := ⟨"12 bcd,aef,afg,ahi,bij,bjkc,ckl,dJK,dKLe,eLHf,fHIg,gIJ",12,0x284000a50008500014001000401404045,[0x228404,0x19d3b30807,0x2440c05,0x78a4615,0x1aca14,0x15b793ce17,0x549024,0x4cd634,0x651444,0x5d5a54,0x855c64,0x7d2274,0x95e084,0x8da694,0xa3e4a4,0x9baab4,0xb468c4,0xac2ed4]⟩
  orientation := row30314Orientation
  cuts := row30314Cuts
  tree := tree30314
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30314_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
