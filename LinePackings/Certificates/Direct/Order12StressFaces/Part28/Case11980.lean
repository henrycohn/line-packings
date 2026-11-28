module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Box10

/-! # Ordered-face row 11980

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree11980 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box11980_0) (box11980_1)) (.split (204896190859312) (box11980_2) (box11980_3))) (.split (206004498580110) (.split (205635062673177) (box11980_4) (box11980_5)) (.split (206373934487043) (box11980_6) (box11980_7)))) (.split (208221114021707) (.split (207482242207841) (box11980_8) (box11980_9)) (box11980_10))

theorem tree11980_checked : tree11980.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11980_0_checked box11980_1_checked) (CoherenceTree.withAngles_split_of box11980_2_checked box11980_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11980_4_checked box11980_5_checked) (CoherenceTree.withAngles_split_of box11980_6_checked box11980_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box11980_8_checked box11980_9_checked) box11980_10_checked))

def case11980 : FaceCase 12 Order12.bounds tab12 where
  index := 11980
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckHI,cIl,dlF,dFGj,eiL,eLf,gJKh",12,0xa14000014010100284021000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0x645444,0x5c1a54,0x82dc64,0x7aa274,0xa5e484,0x9daa94,0x7de8a4,0xad9cb4,0xb4e2c4,0x84aed4]⟩
  orientation := row11980Orientation
  cuts := row11980Cuts
  tree := tree11980
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree11980_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
