module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box15

/-! # Ordered-face row 10569

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10569 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10569_0) (box10569_1)) (.split (204896190859312) (box10569_2) (box10569_3))) (.split (206004498580110) (.split (205635062673177) (box10569_4) (box10569_5)) (.split (206373934487043) (box10569_6) (box10569_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10569_8) (box10569_9)) (.split (207851678114774) (box10569_10) (box10569_11))) (.split (208959985835573) (.split (208590549928640) (box10569_12) (box10569_13)) (.split (209329421742506) (box10569_14) (box10569_15))))

theorem tree10569_checked : tree10569.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10569_0_checked box10569_1_checked) (CoherenceTree.withAngles_split_of box10569_2_checked box10569_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10569_4_checked box10569_5_checked) (CoherenceTree.withAngles_split_of box10569_6_checked box10569_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10569_8_checked box10569_9_checked) (CoherenceTree.withAngles_split_of box10569_10_checked box10569_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10569_12_checked box10569_13_checked) (CoherenceTree.withAngles_split_of box10569_14_checked box10569_15_checked))))

def case10569 : FaceCase 12 Order12.bounds tab12 where
  index := 10569
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,clJ,dJK,dLe,eGHk,ejHf,fIg",12,0x8500121400a100014001000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0x659444,0x5dda54,0x2175d5c66,0x1f455a276,0x126de085,0x52483,0x11b32695,0x4ea93,0x566e3,0x4a8f3]⟩
  orientation := row10569Orientation
  cuts := row10569Cuts
  tree := tree10569
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10569_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
