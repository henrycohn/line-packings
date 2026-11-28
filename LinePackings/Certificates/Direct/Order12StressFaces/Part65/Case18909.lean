module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15

/-! # Ordered-face row 18909

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18909 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18909_0) (box18909_1)) (.split (204896190859312) (box18909_2) (box18909_3))) (.split (206004498580110) (.split (205635062673177) (box18909_4) (box18909_5)) (.split (206373934487043) (box18909_6) (box18909_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18909_8) (box18909_9)) (.split (207851678114774) (box18909_10) (box18909_11))) (.split (208959985835573) (.split (208590549928640) (box18909_12) (box18909_13)) (.split (209329421742506) (box18909_14) (box18909_15))))

theorem tree18909_checked : tree18909.withAngles row18909Pattern row18909Orientation.signs row18909Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18909_0_checked box18909_1_checked) (CoherenceTree.withAngles_split_of box18909_2_checked box18909_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18909_4_checked box18909_5_checked) (CoherenceTree.withAngles_split_of box18909_6_checked box18909_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18909_8_checked box18909_9_checked) (CoherenceTree.withAngles_split_of box18909_10_checked box18909_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18909_12_checked box18909_13_checked) (CoherenceTree.withAngles_split_of box18909_14_checked box18909_15_checked))))

def case18909 : FaceCase 12 Order12.bounds tab12 where
  index := 18909
  code := ⟨"12 bcd,adef,afg,ahib,bij,bkc,clJ,dJK,dLe,eGH,fHl,gkI",12,0x48400021000a100014001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0x1547c9026,0x3c5234,0x133755636,0xcb51445,0xbadda55,0x10bd5c65,0xfa5a275,0x126de085,0x11b32695]⟩
  orientation := row18909Orientation
  cuts := row18909Cuts
  tree := tree18909
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18909_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
