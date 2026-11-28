module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box15

/-! # Ordered-face row 30251

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30251 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30251_0) (box30251_1)) (.split (204896190859312) (box30251_2) (box30251_3))) (.split (206004498580110) (.split (205635062673177) (box30251_4) (box30251_5)) (.split (206373934487043) (box30251_6) (box30251_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30251_8) (box30251_9)) (.split (207851678114774) (box30251_10) (box30251_11))) (.split (208959985835573) (.split (208590549928640) (box30251_12) (box30251_13)) (.split (209329421742506) (box30251_14) (box30251_15))))

theorem tree30251_checked : tree30251.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30251_0_checked box30251_1_checked) (CoherenceTree.withAngles_split_of box30251_2_checked box30251_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30251_4_checked box30251_5_checked) (CoherenceTree.withAngles_split_of box30251_6_checked box30251_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30251_8_checked box30251_9_checked) (CoherenceTree.withAngles_split_of box30251_10_checked box30251_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30251_12_checked box30251_13_checked) (CoherenceTree.withAngles_split_of box30251_14_checked box30251_15_checked))))

def case30251 : FaceCase 12 Order12.bounds tab12 where
  index := 30251
  code := ⟨"12 bcd,aef,afg,aghi,bjk,bkIc,cld,dlK,dFj,eiL,eHf,gJh",12,0x214000214010100084001001401404045,[0x228404,0x330804,0x48940c06,0xf19a4616,0x1aca14,0x2b4e14,0x551024,0x4d5634,0x1969c5446,0x17095da56,0x759864,0x105d5c65,0x6dde74,0xfa2a275,0x147de485,0x13b3aa95]⟩
  orientation := row30251Orientation
  cuts := row30251Cuts
  tree := tree30251
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
