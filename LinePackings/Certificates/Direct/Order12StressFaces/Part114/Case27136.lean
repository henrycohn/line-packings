module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box15

/-! # Ordered-face row 27136

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27136 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27136_0) (box27136_1)) (.split (204896190859312) (box27136_2) (box27136_3))) (.split (206004498580110) (.split (205635062673177) (box27136_4) (box27136_5)) (.split (206373934487043) (box27136_6) (box27136_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27136_8) (box27136_9)) (.split (207851678114774) (box27136_10) (box27136_11))) (.split (208959985835573) (.split (208590549928640) (box27136_12) (box27136_13)) (.split (209329421742506) (box27136_14) (box27136_15))))

theorem tree27136_checked : tree27136.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27136_0_checked box27136_1_checked) (CoherenceTree.withAngles_split_of box27136_2_checked box27136_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27136_4_checked box27136_5_checked) (CoherenceTree.withAngles_split_of box27136_6_checked box27136_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27136_8_checked box27136_9_checked) (CoherenceTree.withAngles_split_of box27136_10_checked box27136_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27136_12_checked box27136_13_checked) (CoherenceTree.withAngles_split_of box27136_14_checked box27136_15_checked))))

def case27136 : FaceCase 12 Order12.bounds tab12 where
  index := 27136
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bkl,clJ,cKi,dhLj,eiG,eHf,fIg",12,0x85000214012100404000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x1d54cd846,0x1b2451e56,0x44a064,0x8cd274,0x168be8a5,0x15742eb5,0x9c6cc4,0xbc24d4]⟩
  orientation := row27136Orientation
  cuts := row27136Cuts
  tree := tree27136
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
