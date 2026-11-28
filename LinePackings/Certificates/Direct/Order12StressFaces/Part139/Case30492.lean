module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30492Box14

/-! # Ordered-face row 30492

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30492 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box30492_0) (.split (204896190859312) (box30492_1) (box30492_2))) (.split (206004498580110) (.split (205635062673177) (box30492_3) (box30492_4)) (.split (206373934487043) (box30492_5) (box30492_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30492_7) (box30492_8)) (.split (207851678114774) (box30492_9) (box30492_10))) (.split (208959985835573) (.split (208590549928640) (box30492_11) (box30492_12)) (.split (209329421742506) (box30492_13) (box30492_14))))

theorem tree30492_checked : tree30492.withAngles row30492Pattern row30492Orientation.signs row30492Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30492_0_checked (CoherenceTree.withAngles_split_of box30492_1_checked box30492_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30492_3_checked box30492_4_checked) (CoherenceTree.withAngles_split_of box30492_5_checked box30492_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30492_7_checked box30492_8_checked) (CoherenceTree.withAngles_split_of box30492_9_checked box30492_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30492_11_checked box30492_12_checked) (CoherenceTree.withAngles_split_of box30492_13_checked box30492_14_checked))))

def case30492 : FaceCase 12 Order12.bounds tab12 where
  index := 30492
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,bIgc,cfJK,cld,dlFj,diGe,eGL,hKi",12,0x850000084012140084001410401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0x151bd1026,0x135b41636,0x31443,0xeb55845,0x2da53,0xda5de55,0x859c64,0x4a063,0x7de274,0x46673,0xa36484,0x9b2a94,0x64e2a4,0x849ab4]⟩
  orientation := row30492Orientation
  cuts := row30492Cuts
  tree := tree30492
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30492_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
