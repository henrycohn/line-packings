module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15

/-! # Ordered-face row 10544

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree10544 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box10544_0) (box10544_1)) (.split (204896190859312) (box10544_2) (box10544_3))) (.split (206004498580110) (.split (205635062673177) (box10544_4) (box10544_5)) (.split (206373934487043) (box10544_6) (box10544_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box10544_8) (box10544_9)) (.split (207851678114774) (box10544_10) (box10544_11))) (.split (208959985835573) (.split (208590549928640) (box10544_12) (box10544_13)) (.split (209329421742506) (box10544_14) (box10544_15))))

theorem tree10544_checked : tree10544.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10544_0_checked box10544_1_checked) (CoherenceTree.withAngles_split_of box10544_2_checked box10544_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10544_4_checked box10544_5_checked) (CoherenceTree.withAngles_split_of box10544_6_checked box10544_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10544_8_checked box10544_9_checked) (CoherenceTree.withAngles_split_of box10544_10_checked box10544_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box10544_12_checked box10544_13_checked) (CoherenceTree.withAngles_split_of box10544_14_checked box10544_15_checked))))

def case10544 : FaceCase 12 Order12.bounds tab12 where
  index := 10544
  code := ⟨"12 bcd,ade,afg,ahib,bijk,ckl,cJh,dgKL,dLje,eiG,eHf,fHI",12,0xa1000214012100014041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x440c24,0x3c5234,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0x4a083,0x147b6485,0x46693,0x1363aa95,0xb3e8a4,0xabaeb4]⟩
  orientation := row10544Orientation
  cuts := row10544Cuts
  tree := tree10544
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree10544_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
