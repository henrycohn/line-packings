module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Box15

/-! # Ordered-face row 8434

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree8434 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box8434_0) (box8434_1)) (.split (204896190859312) (box8434_2) (box8434_3))) (.split (206004498580110) (.split (205635062673177) (box8434_4) (box8434_5)) (.split (206373934487043) (box8434_6) (box8434_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box8434_8) (box8434_9)) (.split (207851678114774) (box8434_10) (box8434_11))) (.split (208959985835573) (.split (208590549928640) (box8434_12) (box8434_13)) (.split (209329421742506) (box8434_14) (box8434_15))))

theorem tree8434_checked : tree8434.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8434_0_checked box8434_1_checked) (CoherenceTree.withAngles_split_of box8434_2_checked box8434_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8434_4_checked box8434_5_checked) (CoherenceTree.withAngles_split_of box8434_6_checked box8434_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8434_8_checked box8434_9_checked) (CoherenceTree.withAngles_split_of box8434_10_checked box8434_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8434_12_checked box8434_13_checked) (CoherenceTree.withAngles_split_of box8434_14_checked box8434_15_checked))))

def case8434 : FaceCase 12 Order12.bounds tab12 where
  index := 8434
  code := ⟨"12 bcd,ade,afg,ahb,bijk,ckl,cIJ,dJKL,eLG,eGHk,ejHf,fHI",12,0xa100121400a100210001000401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x110bb8c26,0xefb45236,0xc8d9445,0xbbc1a55,0x936084,0x52483,0x8b2694,0x4ea93,0xb3e8a4,0xabaeb4,0x566e3,0x4a8f3]⟩
  orientation := row8434Orientation
  cuts := row8434Cuts
  tree := tree8434
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree8434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
