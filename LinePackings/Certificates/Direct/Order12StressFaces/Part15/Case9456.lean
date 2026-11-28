module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Box14

/-! # Ordered-face row 9456

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9456 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box9456_0) (.split (204896190859312) (box9456_1) (box9456_2))) (.split (206004498580110) (.split (205635062673177) (box9456_3) (box9456_4)) (.split (206373934487043) (box9456_5) (box9456_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box9456_7) (box9456_8)) (.split (207851678114774) (box9456_9) (box9456_10))) (.split (208959985835573) (.split (208590549928640) (box9456_11) (box9456_12)) (.split (209329421742506) (box9456_13) (box9456_14))))

theorem tree9456_checked : tree9456.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9456_0_checked (CoherenceTree.withAngles_split_of box9456_1_checked box9456_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9456_3_checked box9456_4_checked) (CoherenceTree.withAngles_split_of box9456_5_checked box9456_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9456_7_checked box9456_8_checked) (CoherenceTree.withAngles_split_of box9456_9_checked box9456_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9456_11_checked box9456_12_checked) (CoherenceTree.withAngles_split_of box9456_13_checked box9456_14_checked))))

def case9456 : FaceCase 12 Order12.bounds tab12 where
  index := 9456
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,ckEl,dlJ,dKe,eLHf,fIg,gJh",12,0x214000850008500014001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0x651444,0x5d5a54,0x2155cdc66,0x1f2552276,0x95da84,0x6d6084,0x8d1894,0x65a694,0x4ece3,0x5e4f3]⟩
  orientation := row9456Orientation
  cuts := row9456Cuts
  tree := tree9456
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
