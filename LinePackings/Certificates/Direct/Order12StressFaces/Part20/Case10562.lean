module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Box15

/-! # Ordered-face row 10562

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10562 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10562_0) (box10562_1)) (.split (204896190859312) (box10562_2) (box10562_3))) (.split (206004498580110) (.split (205635062673177) (box10562_4) (box10562_5)) (.split (206373934487043) (box10562_6) (box10562_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10562_8) (box10562_9)) (.split (207851678114774) (box10562_10) (box10562_11))) (.split (208959985835573) (.split (208590549928640) (box10562_12) (box10562_13)) (.split (209329421742506) (box10562_14) (box10562_15))))

theorem tree10562_checked : tree10562.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10562_0_checked box10562_1_checked) (CoherenceTree.withAngles_split_of box10562_2_checked box10562_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10562_4_checked box10562_5_checked) (CoherenceTree.withAngles_split_of box10562_6_checked box10562_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10562_8_checked box10562_9_checked) (CoherenceTree.withAngles_split_of box10562_10_checked box10562_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10562_12_checked box10562_13_checked) (CoherenceTree.withAngles_split_of box10562_14_checked box10562_15_checked))))

def case10562 : FaceCase 12 Order12.bounds tab12 where
  index := 10562
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,clIJ,dJK,dLGe,eGH,eHf,fIg",12,0x8500021400a100214001000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0x936084,0xa3e484,0x8b2694,0x9baa94,0x46cc3,0x5e0d3]⟩
  orientation := row10562Orientation
  cuts := row10562Cuts
  tree := tree10562
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10562_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
