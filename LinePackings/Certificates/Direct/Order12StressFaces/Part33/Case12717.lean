module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Box14

/-! # Ordered-face row 12717

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12717 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12717_0) (box12717_1)) (.split (204896190859312) (box12717_2) (box12717_3))) (.split (206004498580110) (.split (205635062673177) (box12717_4) (box12717_5)) (.split (206373934487043) (box12717_6) (box12717_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12717_8) (box12717_9)) (.split (207851678114774) (box12717_10) (box12717_11))) (.split (208959985835573) (.split (208590549928640) (box12717_12) (box12717_13)) (box12717_14)))

theorem tree12717_checked : tree12717.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12717_0_checked box12717_1_checked) (CoherenceTree.withAngles_split_of box12717_2_checked box12717_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12717_4_checked box12717_5_checked) (CoherenceTree.withAngles_split_of box12717_6_checked box12717_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12717_8_checked box12717_9_checked) (CoherenceTree.withAngles_split_of box12717_10_checked box12717_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12717_12_checked box12717_13_checked) box12717_14_checked)))

def case12717 : FaceCase 12 Order12.bounds tab12 where
  index := 12717
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,cekI,clh,dgJK,dFL,eLH,eHf,gIJ",12,0x284000214008100084041000411004145,[0x4520405,0x6730805,0x8c03,0x1c613,0x34aca15,0x56bce15,0x112bc0c26,0xf1b4d236,0xcb45445,0xb85da55,0x105d5c65,0xfa2a275,0xa3e484,0x2a883,0x55693,0x9baa94,0x74ecc4,0xbc9ed4]⟩
  orientation := row12717Orientation
  cuts := row12717Cuts
  tree := tree12717
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12717_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
