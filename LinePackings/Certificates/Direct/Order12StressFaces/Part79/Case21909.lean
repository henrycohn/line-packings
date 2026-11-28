module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Box10

/-! # Ordered-face row 21909

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21909 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box21909_0) (.split (204896190859312) (box21909_1) (box21909_2))) (.split (206004498580110) (.split (205635062673177) (box21909_3) (box21909_4)) (.split (206373934487043) (box21909_5) (box21909_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21909_7) (box21909_8)) (box21909_9)) (box21909_10))

theorem tree21909_checked : tree21909.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21909_0_checked (CoherenceTree.withAngles_split_of box21909_1_checked box21909_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21909_3_checked box21909_4_checked) (CoherenceTree.withAngles_split_of box21909_5_checked box21909_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21909_7_checked box21909_8_checked) box21909_9_checked) box21909_10_checked))

def case21909 : FaceCase 12 Order12.bounds tab12 where
  index := 21909
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bklc,clE,cEi,dhK,dKL,eIJf,fJg",12,0x205002814000040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x10dbc8c26,0x551024,0xf3b31236,0x4d5634,0x659444,0x725844,0x5dda54,0x6a1e54,0x956064,0x8d2674,0xa45e84,0x742a94,0xb4e8a4,0xacaeb4]⟩
  orientation := row21909Orientation
  cuts := row21909Cuts
  tree := tree21909
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21909_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
