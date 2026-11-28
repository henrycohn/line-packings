module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27660Box15

/-! # Ordered-face row 27660

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27660 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27660_0) (box27660_1)) (.split (204896190859312) (box27660_2) (box27660_3))) (.split (206004498580110) (.split (205635062673177) (box27660_4) (box27660_5)) (.split (206373934487043) (box27660_6) (box27660_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27660_8) (box27660_9)) (.split (207851678114774) (box27660_10) (box27660_11))) (.split (208959985835573) (.split (208590549928640) (box27660_12) (box27660_13)) (.split (209329421742506) (box27660_14) (box27660_15))))

theorem tree27660_checked : tree27660.withAngles row27660Pattern row27660Orientation.signs row27660Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27660_0_checked box27660_1_checked) (CoherenceTree.withAngles_split_of box27660_2_checked box27660_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27660_4_checked box27660_5_checked) (CoherenceTree.withAngles_split_of box27660_6_checked box27660_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27660_8_checked box27660_9_checked) (CoherenceTree.withAngles_split_of box27660_10_checked box27660_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27660_12_checked box27660_13_checked) (CoherenceTree.withAngles_split_of box27660_14_checked box27660_15_checked))))

def case27660 : FaceCase 12 Order12.bounds tab12 where
  index := 27660
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bHk,ckJ,cEFl,dlj,diGe,fLg,hKi",12,0x850000050012140004028400400404145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x448c24,0x53d024,0x3cd234,0x4b9634,0xe4cd845,0xd921e55,0x4a063,0x46673,0xa5dea4,0x75aab4,0x138de8c5,0x15b424d5]⟩
  orientation := row27660Orientation
  cuts := row27660Cuts
  tree := tree27660
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27660_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
