module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box15

/-! # Ordered-face row 26376

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26376 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26376_0) (box26376_1)) (.split (204896190859312) (box26376_2) (box26376_3))) (.split (206004498580110) (.split (205635062673177) (box26376_4) (box26376_5)) (.split (206373934487043) (box26376_6) (box26376_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26376_8) (box26376_9)) (.split (207851678114774) (box26376_10) (box26376_11))) (.split (208959985835573) (.split (208590549928640) (box26376_12) (box26376_13)) (.split (209329421742506) (box26376_14) (box26376_15))))

theorem tree26376_checked : tree26376.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26376_0_checked box26376_1_checked) (CoherenceTree.withAngles_split_of box26376_2_checked box26376_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26376_4_checked box26376_5_checked) (CoherenceTree.withAngles_split_of box26376_6_checked box26376_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26376_8_checked box26376_9_checked) (CoherenceTree.withAngles_split_of box26376_10_checked box26376_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26376_12_checked box26376_13_checked) (CoherenceTree.withAngles_split_of box26376_14_checked box26376_15_checked))))

def case26376 : FaceCase 12 Order12.bounds tab12 where
  index := 26376
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bjkl,clE,cJK,dKL,eHf,fHI,fIg",12,0x85000a10008500004000408400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0xa3e4a4,0xb468a4,0x9baab4,0xac2eb4]⟩
  orientation := row26376Orientation
  cuts := row26376Cuts
  tree := tree26376
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
