module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15

/-! # Ordered-face row 26397

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26397 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26397_0) (box26397_1)) (.split (204896190859312) (box26397_2) (box26397_3))) (.split (206004498580110) (.split (205635062673177) (box26397_4) (box26397_5)) (.split (206373934487043) (box26397_6) (box26397_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26397_8) (box26397_9)) (.split (207851678114774) (box26397_10) (box26397_11))) (.split (208959985835573) (.split (208590549928640) (box26397_12) (box26397_13)) (.split (209329421742506) (box26397_14) (box26397_15))))

theorem tree26397_checked : tree26397.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26397_0_checked box26397_1_checked) (CoherenceTree.withAngles_split_of box26397_2_checked box26397_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26397_4_checked box26397_5_checked) (CoherenceTree.withAngles_split_of box26397_6_checked box26397_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26397_8_checked box26397_9_checked) (CoherenceTree.withAngles_split_of box26397_10_checked box26397_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26397_12_checked box26397_13_checked) (CoherenceTree.withAngles_split_of box26397_14_checked box26397_15_checked))))

def case26397 : FaceCase 12 Order12.bounds tab12 where
  index := 26397
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bkl,clE,cJi,dhKL,eHk,fjI,fIg",12,0x85001810008100404000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0xb468a4,0xac2eb4,0x8566e4,0x9522f4]⟩
  orientation := row26397Orientation
  cuts := row26397Cuts
  tree := tree26397
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
