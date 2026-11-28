module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Box15

/-! # Ordered-face row 27020

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27020 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27020_0) (box27020_1)) (.split (204896190859312) (box27020_2) (box27020_3))) (.split (206004498580110) (.split (205635062673177) (box27020_4) (box27020_5)) (.split (206373934487043) (box27020_6) (box27020_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27020_8) (box27020_9)) (.split (207851678114774) (box27020_10) (box27020_11))) (.split (208959985835573) (.split (208590549928640) (box27020_12) (box27020_13)) (.split (209329421742506) (box27020_14) (box27020_15))))

theorem tree27020_checked : tree27020.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27020_0_checked box27020_1_checked) (CoherenceTree.withAngles_split_of box27020_2_checked box27020_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27020_4_checked box27020_5_checked) (CoherenceTree.withAngles_split_of box27020_6_checked box27020_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27020_8_checked box27020_9_checked) (CoherenceTree.withAngles_split_of box27020_10_checked box27020_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27020_12_checked box27020_13_checked) (CoherenceTree.withAngles_split_of box27020_14_checked box27020_15_checked))))

def case27020 : FaceCase 12 Order12.bounds tab12 where
  index := 27020
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bHk,ckl,clFi,dhK,eKL,fIJg,gJh",12,0x214002850000100404020400400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x14fbc9026,0x1d233,0x133b39636,0x759844,0x6dde54,0x8956065,0x11a4d275,0xa45ea4,0x742ab4,0xb4e8c4,0xacaed4]⟩
  orientation := row27020Orientation
  cuts := row27020Cuts
  tree := tree27020
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27020_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
