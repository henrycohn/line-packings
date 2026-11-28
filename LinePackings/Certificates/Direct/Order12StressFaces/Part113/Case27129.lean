module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Box15

/-! # Ordered-face row 27129

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27129 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27129_0) (box27129_1)) (.split (204896190859312) (box27129_2) (box27129_3))) (.split (206004498580110) (.split (205635062673177) (box27129_4) (box27129_5)) (.split (206373934487043) (box27129_6) (box27129_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27129_8) (box27129_9)) (.split (207851678114774) (box27129_10) (box27129_11))) (.split (208959985835573) (.split (208590549928640) (box27129_12) (box27129_13)) (.split (209329421742506) (box27129_14) (box27129_15))))

theorem tree27129_checked : tree27129.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27129_0_checked box27129_1_checked) (CoherenceTree.withAngles_split_of box27129_2_checked box27129_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27129_4_checked box27129_5_checked) (CoherenceTree.withAngles_split_of box27129_6_checked box27129_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27129_8_checked box27129_9_checked) (CoherenceTree.withAngles_split_of box27129_10_checked box27129_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27129_12_checked box27129_13_checked) (CoherenceTree.withAngles_split_of box27129_14_checked box27129_15_checked))))

def case27129 : FaceCase 12 Order12.bounds tab12 where
  index := 27129
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bkl,cJK,cKi,dhL,eLG,eGHf,fIJ",12,0x281000294002100404000400400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x755844,0x6d1e54,0x895e065,0x11b4d275,0xa36484,0x9b2a94,0x168be8a5,0x15742eb5]⟩
  orientation := row27129Orientation
  cuts := row27129Cuts
  tree := tree27129
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
