module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13

/-! # Ordered-face row 10458

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10458 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box10458_0) (box10458_1)) (.split (206004498580110) (.split (205635062673177) (box10458_2) (box10458_3)) (.split (206373934487043) (box10458_4) (box10458_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10458_6) (box10458_7)) (.split (207851678114774) (box10458_8) (box10458_9))) (.split (208959985835573) (.split (208590549928640) (box10458_10) (box10458_11)) (.split (209329421742506) (box10458_12) (box10458_13))))

theorem tree10458_checked : tree10458.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10458_0_checked box10458_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10458_2_checked box10458_3_checked) (CoherenceTree.withAngles_split_of box10458_4_checked box10458_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10458_6_checked box10458_7_checked) (CoherenceTree.withAngles_split_of box10458_8_checked box10458_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10458_10_checked box10458_11_checked) (CoherenceTree.withAngles_split_of box10458_12_checked box10458_13_checked))))

def case10458 : FaceCase 12 Order12.bounds tab12 where
  index := 10458
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckHl,clJ,dJF,dLe,eGHk,ejf,fIg",12,0x8500101400a100014021000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x440c24,0x3c5234,0x659444,0x5dda54,0x10badc65,0xf55a275,0x126de085,0x52483,0x11b32695,0x4ea93,0x7ca8a4,0xacdcb4]⟩
  orientation := row10458Orientation
  cuts := row10458Cuts
  tree := tree10458
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10458_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
