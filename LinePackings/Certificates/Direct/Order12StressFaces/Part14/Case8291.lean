module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box15

/-! # Ordered-face row 8291

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree8291 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box8291_0) (box8291_1)) (.split (204896190859312) (box8291_2) (box8291_3))) (.split (206004498580110) (.split (205635062673177) (box8291_4) (box8291_5)) (.split (206373934487043) (box8291_6) (box8291_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box8291_8) (box8291_9)) (.split (207851678114774) (box8291_10) (box8291_11))) (.split (208959985835573) (.split (208590549928640) (box8291_12) (box8291_13)) (.split (209329421742506) (box8291_14) (box8291_15))))

theorem tree8291_checked : tree8291.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8291_0_checked box8291_1_checked) (CoherenceTree.withAngles_split_of box8291_2_checked box8291_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8291_4_checked box8291_5_checked) (CoherenceTree.withAngles_split_of box8291_6_checked box8291_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8291_8_checked box8291_9_checked) (CoherenceTree.withAngles_split_of box8291_10_checked box8291_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8291_12_checked box8291_13_checked) (CoherenceTree.withAngles_split_of box8291_14_checked box8291_15_checked))))

def case8291 : FaceCase 12 Order12.bounds tab12 where
  index := 8291
  code := ⟨"12 bcd,ade,afg,ahb,biGjk,ckl,cIEJ,dJL,eLG,eGHk,ejf,fHI",12,0xa100101400a100210001008401004145,[0x8aa20406,0xce9b0806,0x8c03,0x1c613,0x69aaca16,0xad93ce16,0x110bb8c26,0xefb45236,0xc8d9445,0xbbc1a55,0x49a83,0x36083,0x52483,0x45893,0x32693,0x4ea93,0x167ca8a5,0x159baeb5]⟩
  orientation := row8291Orientation
  cuts := row8291Cuts
  tree := tree8291
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree8291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
