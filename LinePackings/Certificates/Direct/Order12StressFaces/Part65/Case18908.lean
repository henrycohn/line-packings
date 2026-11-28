module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Box15

/-! # Ordered-face row 18908

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18908 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18908_0) (box18908_1)) (.split (204896190859312) (box18908_2) (box18908_3))) (.split (206004498580110) (.split (205635062673177) (box18908_4) (box18908_5)) (.split (206373934487043) (box18908_6) (box18908_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18908_8) (box18908_9)) (.split (207851678114774) (box18908_10) (box18908_11))) (.split (208959985835573) (.split (208590549928640) (box18908_12) (box18908_13)) (.split (209329421742506) (box18908_14) (box18908_15))))

theorem tree18908_checked : tree18908.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18908_0_checked box18908_1_checked) (CoherenceTree.withAngles_split_of box18908_2_checked box18908_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18908_4_checked box18908_5_checked) (CoherenceTree.withAngles_split_of box18908_6_checked box18908_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18908_8_checked box18908_9_checked) (CoherenceTree.withAngles_split_of box18908_10_checked box18908_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18908_12_checked box18908_13_checked) (CoherenceTree.withAngles_split_of box18908_14_checked box18908_15_checked))))

def case18908 : FaceCase 12 Order12.bounds tab12 where
  index := 18908
  code := ⟨"12 bcd,adef,afg,ahib,bij,bkc,clJ,dJK,dKLe,eGH,fHIl,gkI",12,0x484000a1000a100014001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0x1547c9026,0x3c5234,0x133755636,0xcb51445,0xbadda55,0x855c64,0x7d2274,0x126de085,0x11b32695,0x5eb03,0x52d13]⟩
  orientation := row18908Orientation
  cuts := row18908Cuts
  tree := tree18908
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18908_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
