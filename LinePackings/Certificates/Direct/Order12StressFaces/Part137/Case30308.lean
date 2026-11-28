module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Box15

/-! # Ordered-face row 30308

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30308 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30308_0) (box30308_1)) (.split (204896190859312) (box30308_2) (box30308_3))) (.split (206004498580110) (.split (205635062673177) (box30308_4) (box30308_5)) (.split (206373934487043) (box30308_6) (box30308_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30308_8) (box30308_9)) (.split (207851678114774) (box30308_10) (box30308_11))) (.split (208959985835573) (.split (208590549928640) (box30308_12) (box30308_13)) (.split (209329421742506) (box30308_14) (box30308_15))))

theorem tree30308_checked : tree30308.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30308_0_checked box30308_1_checked) (CoherenceTree.withAngles_split_of box30308_2_checked box30308_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30308_4_checked box30308_5_checked) (CoherenceTree.withAngles_split_of box30308_6_checked box30308_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30308_8_checked box30308_9_checked) (CoherenceTree.withAngles_split_of box30308_10_checked box30308_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30308_12_checked box30308_13_checked) (CoherenceTree.withAngles_split_of box30308_14_checked box30308_15_checked))))

def case30308 : FaceCase 12 Order12.bounds tab12 where
  index := 30308
  code := ⟨"12 bcd,aef,afg,ahi,bij,bHkc,ckl,dJFK,dKLe,eLH,fHIg,gIJ",12,0x284000a50008100014021000401404045,[0x228404,0x19d3b30807,0x2440c05,0x78a4615,0x1aca14,0x15b793ce17,0xa7c9025,0x99b9635,0x651444,0x5d5a54,0x855c64,0x7d2274,0x95e084,0x8da694,0x51ea3,0x3aab3,0xb468c4,0xac2ed4]⟩
  orientation := row30308Orientation
  cuts := row30308Cuts
  tree := tree30308
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30308_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
