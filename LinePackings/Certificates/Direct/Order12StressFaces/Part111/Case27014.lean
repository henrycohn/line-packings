module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Box15

/-! # Ordered-face row 27014

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27014 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27014_0) (box27014_1)) (.split (204896190859312) (box27014_2) (box27014_3))) (.split (206004498580110) (.split (205635062673177) (box27014_4) (box27014_5)) (.split (206373934487043) (box27014_6) (box27014_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27014_8) (box27014_9)) (.split (207851678114774) (box27014_10) (box27014_11))) (.split (208959985835573) (.split (208590549928640) (box27014_12) (box27014_13)) (.split (209329421742506) (box27014_14) (box27014_15))))

theorem tree27014_checked : tree27014.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27014_0_checked box27014_1_checked) (CoherenceTree.withAngles_split_of box27014_2_checked box27014_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27014_4_checked box27014_5_checked) (CoherenceTree.withAngles_split_of box27014_6_checked box27014_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27014_8_checked box27014_9_checked) (CoherenceTree.withAngles_split_of box27014_10_checked box27014_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27014_12_checked box27014_13_checked) (CoherenceTree.withAngles_split_of box27014_14_checked box27014_15_checked))))

def case27014 : FaceCase 12 Order12.bounds tab12 where
  index := 27014
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bHk,ckIJ,cJFl,dlG,eGH,fLg,hKi",12,0x85000005000a100204020400400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0xa7c9025,0x1d233,0x99b9635,0x74d844,0x6c9e54,0x8936065,0x1164d275,0xa5dea4,0x75aab4,0x8de8c4,0xada0d4]⟩
  orientation := row27014Orientation
  cuts := row27014Cuts
  tree := tree27014
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27014_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
