module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Box15

/-! # Ordered-face row 10526

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10526 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10526_0) (box10526_1)) (.split (204896190859312) (box10526_2) (box10526_3))) (.split (206004498580110) (.split (205635062673177) (box10526_4) (box10526_5)) (.split (206373934487043) (box10526_6) (box10526_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10526_8) (box10526_9)) (.split (207851678114774) (box10526_10) (box10526_11))) (.split (208959985835573) (.split (208590549928640) (box10526_12) (box10526_13)) (.split (209329421742506) (box10526_14) (box10526_15))))

theorem tree10526_checked : tree10526.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10526_0_checked box10526_1_checked) (CoherenceTree.withAngles_split_of box10526_2_checked box10526_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10526_4_checked box10526_5_checked) (CoherenceTree.withAngles_split_of box10526_6_checked box10526_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10526_8_checked box10526_9_checked) (CoherenceTree.withAngles_split_of box10526_10_checked box10526_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10526_12_checked box10526_13_checked) (CoherenceTree.withAngles_split_of box10526_14_checked box10526_15_checked))))

def case10526 : FaceCase 12 Order12.bounds tab12 where
  index := 10526
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,cIJ,dJKL,dLGe,eGH,eHf,fHI",12,0xa100021400a100214001000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0xa3e484,0x8b2694,0x9baa94,0xb3e8a4,0xabaeb4]⟩
  orientation := row10526Orientation
  cuts := row10526Cuts
  tree := tree10526
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
