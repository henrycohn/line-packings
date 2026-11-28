module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Box12

/-! # Ordered-face row 26719

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26719 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box26719_0) (box26719_1)) (.split (206004498580110) (box26719_2) (.split (206373934487043) (box26719_3) (box26719_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26719_5) (box26719_6)) (.split (207851678114774) (box26719_7) (box26719_8))) (.split (208959985835573) (.split (208590549928640) (box26719_9) (box26719_10)) (.split (209329421742506) (box26719_11) (box26719_12))))

theorem tree26719_checked : tree26719.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26719_0_checked box26719_1_checked) (CoherenceTree.withAngles_split_of box26719_2_checked (CoherenceTree.withAngles_split_of box26719_3_checked box26719_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26719_5_checked box26719_6_checked) (CoherenceTree.withAngles_split_of box26719_7_checked box26719_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26719_9_checked box26719_10_checked) (CoherenceTree.withAngles_split_of box26719_11_checked box26719_12_checked))))

def case26719 : FaceCase 12 Order12.bounds tab12 where
  index := 26719
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bHk,ckJ,cJFl,dle,eGH,fLg,hKi",12,0x85000005000a100014020400400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0xa7c9025,0x1d233,0x99b9635,0x74d844,0x6c9e54,0x22063,0x45273,0x24dada086,0x237a32696,0xa5dea4,0x75aab4]⟩
  orientation := row26719Orientation
  cuts := row26719Cuts
  tree := tree26719
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26719_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
