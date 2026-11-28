module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box15

/-! # Ordered-face row 10541

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10541 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10541_0) (box10541_1)) (.split (204896190859312) (box10541_2) (box10541_3))) (.split (206004498580110) (.split (205635062673177) (box10541_4) (box10541_5)) (.split (206373934487043) (box10541_6) (box10541_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10541_8) (box10541_9)) (.split (207851678114774) (box10541_10) (box10541_11))) (.split (208959985835573) (.split (208590549928640) (box10541_12) (box10541_13)) (.split (209329421742506) (box10541_14) (box10541_15))))

theorem tree10541_checked : tree10541.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10541_0_checked box10541_1_checked) (CoherenceTree.withAngles_split_of box10541_2_checked box10541_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10541_4_checked box10541_5_checked) (CoherenceTree.withAngles_split_of box10541_6_checked box10541_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10541_8_checked box10541_9_checked) (CoherenceTree.withAngles_split_of box10541_10_checked box10541_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10541_12_checked box10541_13_checked) (CoherenceTree.withAngles_split_of box10541_14_checked box10541_15_checked))))

def case10541 : FaceCase 12 Order12.bounds tab12 where
  index := 10541
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,cJh,dgK,dLe,eLG,eHf,fIJ",12,0x281000214002100014041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x440c24,0x3c5234,0xc9d9445,0xbbc9a55,0x2175d5c66,0x1f455a276,0x95e084,0x147b6485,0x8da694,0x1363aa95]⟩
  orientation := row10541Orientation
  cuts := row10541Cuts
  tree := tree10541
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10541_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
