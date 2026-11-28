module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Box15

/-! # Ordered-face row 18788

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18788 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18788_0) (box18788_1)) (.split (204896190859312) (box18788_2) (box18788_3))) (.split (206004498580110) (.split (205635062673177) (box18788_4) (box18788_5)) (.split (206373934487043) (box18788_6) (box18788_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18788_8) (box18788_9)) (.split (207851678114774) (box18788_10) (box18788_11))) (.split (208959985835573) (.split (208590549928640) (box18788_12) (box18788_13)) (.split (209329421742506) (box18788_14) (box18788_15))))

theorem tree18788_checked : tree18788.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18788_0_checked box18788_1_checked) (CoherenceTree.withAngles_split_of box18788_2_checked box18788_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18788_4_checked box18788_5_checked) (CoherenceTree.withAngles_split_of box18788_6_checked box18788_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18788_8_checked box18788_9_checked) (CoherenceTree.withAngles_split_of box18788_10_checked box18788_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18788_12_checked box18788_13_checked) (CoherenceTree.withAngles_split_of box18788_14_checked box18788_15_checked))))

def case18788 : FaceCase 12 Order12.bounds tab12 where
  index := 18788
  code := ⟨"12 bcd,adef,afg,ahib,bij,bjkc,cIl,dlK,dKGe,eLf,fHI,gJh",12,0x214000a10000500214001000401404145,[0x228404,0xceb30806,0x8c03,0x1c613,0x1aca14,0xadbbce16,0x440c24,0x549024,0x3c5234,0x4cd634,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x12bb6085,0x1165a695,0x147de4a5,0x13b3aab5]⟩
  orientation := row18788Orientation
  cuts := row18788Cuts
  tree := tree18788
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18788_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
