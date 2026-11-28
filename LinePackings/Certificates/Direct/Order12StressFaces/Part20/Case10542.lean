module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Box15

/-! # Ordered-face row 10542

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10542 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10542_0) (box10542_1)) (.split (204896190859312) (box10542_2) (box10542_3))) (.split (206004498580110) (.split (205635062673177) (box10542_4) (box10542_5)) (.split (206373934487043) (box10542_6) (box10542_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10542_8) (box10542_9)) (.split (207851678114774) (box10542_10) (box10542_11))) (.split (208959985835573) (.split (208590549928640) (box10542_12) (box10542_13)) (.split (209329421742506) (box10542_14) (box10542_15))))

theorem tree10542_checked : tree10542.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10542_0_checked box10542_1_checked) (CoherenceTree.withAngles_split_of box10542_2_checked box10542_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10542_4_checked box10542_5_checked) (CoherenceTree.withAngles_split_of box10542_6_checked box10542_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10542_8_checked box10542_9_checked) (CoherenceTree.withAngles_split_of box10542_10_checked box10542_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10542_12_checked box10542_13_checked) (CoherenceTree.withAngles_split_of box10542_14_checked box10542_15_checked))))

def case10542 : FaceCase 12 Order12.bounds tab12 where
  index := 10542
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,cJh,dgK,dLje,eiLG,eHf,fIJ",12,0x281000214012100014041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x440c24,0x3c5234,0xc9d9445,0xbbc9a55,0x2175d5c66,0x1f455a276,0x4a083,0x147b6485,0x46693,0x1363aa95,0x4af03,0x5a713]⟩
  orientation := row10542Orientation
  cuts := row10542Cuts
  tree := tree10542
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10542_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
