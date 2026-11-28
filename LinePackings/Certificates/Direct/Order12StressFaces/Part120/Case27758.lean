module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15

/-! # Ordered-face row 27758

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27758 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27758_0) (box27758_1)) (.split (204896190859312) (box27758_2) (box27758_3))) (.split (206004498580110) (.split (205635062673177) (box27758_4) (box27758_5)) (.split (206373934487043) (box27758_6) (box27758_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27758_8) (box27758_9)) (.split (207851678114774) (box27758_10) (box27758_11))) (.split (208959985835573) (.split (208590549928640) (box27758_12) (box27758_13)) (.split (209329421742506) (box27758_14) (box27758_15))))

theorem tree27758_checked : tree27758.withAngles row27758Pattern row27758Orientation.signs row27758Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27758_0_checked box27758_1_checked) (CoherenceTree.withAngles_split_of box27758_2_checked box27758_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27758_4_checked box27758_5_checked) (CoherenceTree.withAngles_split_of box27758_6_checked box27758_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27758_8_checked box27758_9_checked) (CoherenceTree.withAngles_split_of box27758_10_checked box27758_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27758_12_checked box27758_13_checked) (CoherenceTree.withAngles_split_of box27758_14_checked box27758_15_checked))))

def case27758 : FaceCase 12 Order12.bounds tab12 where
  index := 27758
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bek,ckJ,cEl,dlj,diGe,fLg,hKi",12,0x850000050012140004008400410404145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x448c24,0x29023,0x3cd234,0x25633,0xe4cd845,0xd921e55,0x4a063,0x46673,0xaa5de85,0xeb55695,0x138de8c5,0x15b424d5]⟩
  orientation := row27758Orientation
  cuts := row27758Cuts
  tree := tree27758
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27758_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
