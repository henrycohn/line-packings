module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Box15

/-! # Ordered-face row 27133

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27133 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27133_0) (box27133_1)) (.split (204896190859312) (box27133_2) (box27133_3))) (.split (206004498580110) (.split (205635062673177) (box27133_4) (box27133_5)) (.split (206373934487043) (box27133_6) (box27133_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27133_8) (box27133_9)) (.split (207851678114774) (box27133_10) (box27133_11))) (.split (208959985835573) (.split (208590549928640) (box27133_12) (box27133_13)) (.split (209329421742506) (box27133_14) (box27133_15))))

theorem tree27133_checked : tree27133.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27133_0_checked box27133_1_checked) (CoherenceTree.withAngles_split_of box27133_2_checked box27133_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27133_4_checked box27133_5_checked) (CoherenceTree.withAngles_split_of box27133_6_checked box27133_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27133_8_checked box27133_9_checked) (CoherenceTree.withAngles_split_of box27133_10_checked box27133_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27133_12_checked box27133_13_checked) (CoherenceTree.withAngles_split_of box27133_14_checked box27133_15_checked))))

def case27133 : FaceCase 12 Order12.bounds tab12 where
  index := 27133
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bkl,clJ,cJKi,dhL,eGH,eHf,fIg",12,0x8500021400a100404000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x74d844,0x6c9e54,0x1126de066,0x23664d276,0xa3e484,0x9baa94,0x168be8a5,0x15742eb5]⟩
  orientation := row27133Orientation
  cuts := row27133Cuts
  tree := tree27133
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
