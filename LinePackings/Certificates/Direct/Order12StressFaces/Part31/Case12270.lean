module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Box14

/-! # Ordered-face row 12270

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12270 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box12270_0) (.split (204896190859312) (box12270_1) (box12270_2))) (.split (206004498580110) (.split (205635062673177) (box12270_3) (box12270_4)) (.split (206373934487043) (box12270_5) (box12270_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12270_7) (box12270_8)) (.split (207851678114774) (box12270_9) (box12270_10))) (.split (208959985835573) (.split (208590549928640) (box12270_11) (box12270_12)) (.split (209329421742506) (box12270_13) (box12270_14))))

theorem tree12270_checked : tree12270.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12270_0_checked (CoherenceTree.withAngles_split_of box12270_1_checked box12270_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12270_3_checked box12270_4_checked) (CoherenceTree.withAngles_split_of box12270_5_checked box12270_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12270_7_checked box12270_8_checked) (CoherenceTree.withAngles_split_of box12270_9_checked box12270_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12270_11_checked box12270_12_checked) (CoherenceTree.withAngles_split_of box12270_13_checked box12270_14_checked))))

def case12270 : FaceCase 12 Order12.bounds tab12 where
  index := 12270
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJh,dgKL,dFj,eiGk,ejHl,fkH",12,0x421001204012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x105ddc65,0xfb2a275,0x52483,0x4ea93,0x7566c4,0x951ed4,0x5eae3,0x52cf3]⟩
  orientation := row12270Orientation
  cuts := row12270Cuts
  tree := tree12270
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
