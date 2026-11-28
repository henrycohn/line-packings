module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15

/-! # Ordered-face row 21891

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21891 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21891_0) (box21891_1)) (.split (204896190859312) (box21891_2) (box21891_3))) (.split (206004498580110) (.split (205635062673177) (box21891_4) (box21891_5)) (.split (206373934487043) (box21891_6) (box21891_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21891_8) (box21891_9)) (.split (207851678114774) (box21891_10) (box21891_11))) (.split (208959985835573) (.split (208590549928640) (box21891_12) (box21891_13)) (.split (209329421742506) (box21891_14) (box21891_15))))

theorem tree21891_checked : tree21891.withAngles row21891Pattern row21891Orientation.signs row21891Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21891_0_checked box21891_1_checked) (CoherenceTree.withAngles_split_of box21891_2_checked box21891_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21891_4_checked box21891_5_checked) (CoherenceTree.withAngles_split_of box21891_6_checked box21891_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21891_8_checked box21891_9_checked) (CoherenceTree.withAngles_split_of box21891_10_checked box21891_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21891_12_checked box21891_13_checked) (CoherenceTree.withAngles_split_of box21891_14_checked box21891_15_checked))))

def case21891 : FaceCase 12 Order12.bounds tab12 where
  index := 21891
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bkc,cJE,cEi,dhl,dlG,eLf,iKj",12,0x940000014002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0x193bd1446,0x725844,0x175b49a56,0x6a1e54,0x95a064,0x8de674,0x14bc5e85,0xe85aa95]⟩
  orientation := row21891Orientation
  cuts := row21891Cuts
  tree := tree21891
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21891_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
