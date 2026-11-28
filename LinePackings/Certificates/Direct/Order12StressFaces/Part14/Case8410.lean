module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Box14

/-! # Ordered-face row 8410

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree8410 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box8410_0) (box8410_1)) (.split (204896190859312) (box8410_2) (box8410_3))) (.split (206004498580110) (.split (205635062673177) (box8410_4) (box8410_5)) (.split (206373934487043) (box8410_6) (box8410_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box8410_8) (box8410_9)) (.split (207851678114774) (box8410_10) (box8410_11))) (.split (208959985835573) (.split (208590549928640) (box8410_12) (box8410_13)) (box8410_14)))

theorem tree8410_checked : tree8410.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8410_0_checked box8410_1_checked) (CoherenceTree.withAngles_split_of box8410_2_checked box8410_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8410_4_checked box8410_5_checked) (CoherenceTree.withAngles_split_of box8410_6_checked box8410_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8410_8_checked box8410_9_checked) (CoherenceTree.withAngles_split_of box8410_10_checked box8410_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8410_12_checked box8410_13_checked) box8410_14_checked)))

def case8410 : FaceCase 12 Order12.bounds tab12 where
  index := 8410
  code := ⟨"12 bcd,ade,afg,ahb,bijf,cek,cIJ,dJKl,elG,eGHk,fjHL,hKi",12,0x85000121000a100210001000411004145,[0x4520405,0xce9b0806,0x8c03,0x1c613,0x34aca15,0xad93ce16,0x110b38c26,0xefbc5236,0x191bd1446,0x175b41a56,0x936084,0x552484,0x9d5694,0x8b2694,0x566e3,0x5aae3,0x4a8f3,0x52ef3]⟩
  orientation := row8410Orientation
  cuts := row8410Cuts
  tree := tree8410
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree8410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
