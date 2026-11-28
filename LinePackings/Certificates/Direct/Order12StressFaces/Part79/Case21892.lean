module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Box11

/-! # Ordered-face row 21892

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21892 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box21892_0) (box21892_1)) (.split (206004498580110) (.split (205635062673177) (box21892_2) (box21892_3)) (.split (206373934487043) (box21892_4) (box21892_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21892_6) (box21892_7)) (.split (207851678114774) (box21892_8) (box21892_9))) (.split (208959985835573) (box21892_10) (box21892_11)))

theorem tree21892_checked : tree21892.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21892_0_checked box21892_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21892_2_checked box21892_3_checked) (CoherenceTree.withAngles_split_of box21892_4_checked box21892_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21892_6_checked box21892_7_checked) (CoherenceTree.withAngles_split_of box21892_8_checked box21892_9_checked)) (CoherenceTree.withAngles_split_of box21892_10_checked box21892_11_checked)))

def case21892 : FaceCase 12 Order12.bounds tab12 where
  index := 21892
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bkc,cJE,cEi,dhlj,dilG,eLf,iKj",12,0x940000014012040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0x193bd1446,0x725844,0x175b49a56,0x6a1e54,0x4a063,0x46673,0x14bc5e85,0xe85aa95,0x4ad03,0x5e713]⟩
  orientation := row21892Orientation
  cuts := row21892Cuts
  tree := tree21892
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21892_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
