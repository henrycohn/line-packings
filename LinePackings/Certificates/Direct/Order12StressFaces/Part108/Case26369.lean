module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box15

/-! # Ordered-face row 26369

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26369 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26369_0) (box26369_1)) (.split (204896190859312) (box26369_2) (box26369_3))) (.split (206004498580110) (.split (205635062673177) (box26369_4) (box26369_5)) (.split (206373934487043) (box26369_6) (box26369_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26369_8) (box26369_9)) (.split (207851678114774) (box26369_10) (box26369_11))) (.split (208959985835573) (.split (208590549928640) (box26369_12) (box26369_13)) (.split (209329421742506) (box26369_14) (box26369_15))))

theorem tree26369_checked : tree26369.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26369_0_checked box26369_1_checked) (CoherenceTree.withAngles_split_of box26369_2_checked box26369_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26369_4_checked box26369_5_checked) (CoherenceTree.withAngles_split_of box26369_6_checked box26369_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26369_8_checked box26369_9_checked) (CoherenceTree.withAngles_split_of box26369_10_checked box26369_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26369_12_checked box26369_13_checked) (CoherenceTree.withAngles_split_of box26369_14_checked box26369_15_checked))))

def case26369 : FaceCase 12 Order12.bounds tab12 where
  index := 26369
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,clE,cJKi,dhL,eHf,fHl,gkI",12,0x484000210008500404000408400444145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0xa3e4a4,0x9baab4,0x85eae4,0xa5a2f4]⟩
  orientation := row26369Orientation
  cuts := row26369Cuts
  tree := tree26369
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
