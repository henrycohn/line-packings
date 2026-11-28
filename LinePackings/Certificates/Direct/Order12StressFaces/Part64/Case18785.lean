module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Box12

/-! # Ordered-face row 18785

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18785 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box18785_0) (box18785_1)) (.split (206004498580110) (.split (205635062673177) (box18785_2) (box18785_3)) (.split (206373934487043) (box18785_4) (box18785_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18785_6) (box18785_7)) (.split (207851678114774) (box18785_8) (box18785_9))) (.split (208959985835573) (.split (208590549928640) (box18785_10) (box18785_11)) (box18785_12)))

theorem tree18785_checked : tree18785.withAngles row18785Pattern row18785Orientation.signs row18785Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18785_0_checked box18785_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18785_2_checked box18785_3_checked) (CoherenceTree.withAngles_split_of box18785_4_checked box18785_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18785_6_checked box18785_7_checked) (CoherenceTree.withAngles_split_of box18785_8_checked box18785_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18785_10_checked box18785_11_checked) box18785_12_checked)))

def case18785 : FaceCase 12 Order12.bounds tab12 where
  index := 18785
  code := ⟨"12 bcd,adef,afg,ahib,bij,bjkc,cIl,dlJK,dKGe,eLHf,fHI,gJh",12,0x214000a10008500214001000401404145,[0x228404,0xceb30806,0x8c03,0x1c613,0x1aca14,0xadbbce16,0x440c24,0x549024,0x3c5234,0x4cd634,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x12bb6085,0x1165a695,0xa3e4a4,0x9baab4,0x4ece3,0x5e4f3]⟩
  orientation := row18785Orientation
  cuts := row18785Cuts
  tree := tree18785
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18785_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
