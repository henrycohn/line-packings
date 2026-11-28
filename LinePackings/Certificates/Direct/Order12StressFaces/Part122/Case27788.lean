module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Box15

/-! # Ordered-face row 27788

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27788 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27788_0) (box27788_1)) (.split (204896190859312) (box27788_2) (box27788_3))) (.split (206004498580110) (.split (205635062673177) (box27788_4) (box27788_5)) (.split (206373934487043) (box27788_6) (box27788_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27788_8) (box27788_9)) (.split (207851678114774) (box27788_10) (box27788_11))) (.split (208959985835573) (.split (208590549928640) (box27788_12) (box27788_13)) (.split (209329421742506) (box27788_14) (box27788_15))))

theorem tree27788_checked : tree27788.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27788_0_checked box27788_1_checked) (CoherenceTree.withAngles_split_of box27788_2_checked box27788_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27788_4_checked box27788_5_checked) (CoherenceTree.withAngles_split_of box27788_6_checked box27788_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27788_8_checked box27788_9_checked) (CoherenceTree.withAngles_split_of box27788_10_checked box27788_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27788_12_checked box27788_13_checked) (CoherenceTree.withAngles_split_of box27788_14_checked box27788_15_checked))))

def case27788 : FaceCase 12 Order12.bounds tab12 where
  index := 27788
  code := ⟨"12 bcd,adef,agh,aijb,bjHk,bkg,cfl,clEi,dhK,dLe,eIf,gJh",12,0x214000814000140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0x759844,0x6dde54,0x4aed5d6067,0x468a65a677,0xa45e84,0x7de484,0x9d9c94,0x742a94]⟩
  orientation := row27788Orientation
  cuts := row27788Cuts
  tree := tree27788
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27788_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
