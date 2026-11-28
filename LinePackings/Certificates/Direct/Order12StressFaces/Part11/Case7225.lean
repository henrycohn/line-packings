module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box15

/-! # Ordered-face row 7225

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree7225 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box7225_0) (box7225_1)) (.split (204896190859312) (box7225_2) (box7225_3))) (.split (206004498580110) (.split (205635062673177) (box7225_4) (box7225_5)) (.split (206373934487043) (box7225_6) (box7225_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box7225_8) (box7225_9)) (.split (207851678114774) (box7225_10) (box7225_11))) (.split (208959985835573) (.split (208590549928640) (box7225_12) (box7225_13)) (.split (209329421742506) (box7225_14) (box7225_15))))

theorem tree7225_checked : tree7225.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7225_0_checked box7225_1_checked) (CoherenceTree.withAngles_split_of box7225_2_checked box7225_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7225_4_checked box7225_5_checked) (CoherenceTree.withAngles_split_of box7225_6_checked box7225_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7225_8_checked box7225_9_checked) (CoherenceTree.withAngles_split_of box7225_10_checked box7225_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box7225_12_checked box7225_13_checked) (CoherenceTree.withAngles_split_of box7225_14_checked box7225_15_checked))))

def case7225 : FaceCase 12 Order12.bounds tab12 where
  index := 7225
  code := ⟨"12 bcd,ade,afg,aghib,bjk,ckI,cld,dlK,dFj,eiL,eHf,gJh",12,0x214000214010100084001001401004145,[0x8aa20406,0x330804,0x8c03,0x1c613,0x69aaca16,0x2b4e14,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x759864,0x105d5c65,0x6dde74,0xfa2a275,0x147de485,0x13b3aa95]⟩
  orientation := row7225Orientation
  cuts := row7225Cuts
  tree := tree7225
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree7225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
