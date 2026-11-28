module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Box12

/-! # Ordered-face row 18887

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18887 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18887_0) (box18887_1)) (.split (204896190859312) (box18887_2) (box18887_3))) (.split (206004498580110) (.split (205635062673177) (box18887_4) (box18887_5)) (.split (206373934487043) (box18887_6) (box18887_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18887_8) (box18887_9)) (box18887_10)) (.split (208959985835573) (box18887_11) (box18887_12)))

theorem tree18887_checked : tree18887.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18887_0_checked box18887_1_checked) (CoherenceTree.withAngles_split_of box18887_2_checked box18887_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18887_4_checked box18887_5_checked) (CoherenceTree.withAngles_split_of box18887_6_checked box18887_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18887_8_checked box18887_9_checked) box18887_10_checked) (CoherenceTree.withAngles_split_of box18887_11_checked box18887_12_checked)))

def case18887 : FaceCase 12 Order12.bounds tab12 where
  index := 18887
  code := ⟨"12 bcd,adef,afg,ahib,bij,bkc,ckl,dJK,dKLe,eLH,fHIg,gIJ",12,0x284000a50008100014001000401404145,[0x228404,0x19d3b30807,0x8c03,0x1c613,0x1aca14,0x15b793ce17,0x440c24,0x1547c9026,0x3c5234,0x133755636,0x651444,0x5d5a54,0x855c64,0x7d2274,0x95e084,0x8da694,0xb468c4,0xac2ed4]⟩
  orientation := row18887Orientation
  cuts := row18887Cuts
  tree := tree18887
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18887_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
