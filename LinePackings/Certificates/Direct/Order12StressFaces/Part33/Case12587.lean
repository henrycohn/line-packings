module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Box14

/-! # Ordered-face row 12587

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12587 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12587_0) (box12587_1)) (.split (204896190859312) (box12587_2) (box12587_3))) (.split (206004498580110) (.split (205635062673177) (box12587_4) (box12587_5)) (.split (206373934487043) (box12587_6) (box12587_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12587_8) (box12587_9)) (.split (207851678114774) (box12587_10) (box12587_11))) (.split (208959985835573) (.split (208590549928640) (box12587_12) (box12587_13)) (box12587_14)))

theorem tree12587_checked : tree12587.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12587_0_checked box12587_1_checked) (CoherenceTree.withAngles_split_of box12587_2_checked box12587_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12587_4_checked box12587_5_checked) (CoherenceTree.withAngles_split_of box12587_6_checked box12587_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12587_8_checked box12587_9_checked) (CoherenceTree.withAngles_split_of box12587_10_checked box12587_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12587_12_checked box12587_13_checked) box12587_14_checked)))

def case12587 : FaceCase 12 Order12.bounds tab12 where
  index := 12587
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cek,clh,dgJK,dKL,eLH,eHIf,gIJ",12,0x284000a14008100004041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x112bc0c26,0xf1b4d236,0x1968d1446,0x17585da56,0x855c64,0x7d2274,0xa3e484,0x2a883,0x55693,0x9baa94,0x74ecc4,0xbc9ed4]⟩
  orientation := row12587Orientation
  cuts := row12587Cuts
  tree := tree12587
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
