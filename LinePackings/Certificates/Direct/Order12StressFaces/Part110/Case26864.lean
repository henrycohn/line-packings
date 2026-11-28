module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Box15

/-! # Ordered-face row 26864

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26864 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26864_0) (box26864_1)) (.split (204896190859312) (box26864_2) (box26864_3))) (.split (206004498580110) (.split (205635062673177) (box26864_4) (box26864_5)) (.split (206373934487043) (box26864_6) (box26864_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26864_8) (box26864_9)) (.split (207851678114774) (box26864_10) (box26864_11))) (.split (208959985835573) (.split (208590549928640) (box26864_12) (box26864_13)) (.split (209329421742506) (box26864_14) (box26864_15))))

theorem tree26864_checked : tree26864.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26864_0_checked box26864_1_checked) (CoherenceTree.withAngles_split_of box26864_2_checked box26864_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26864_4_checked box26864_5_checked) (CoherenceTree.withAngles_split_of box26864_6_checked box26864_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26864_8_checked box26864_9_checked) (CoherenceTree.withAngles_split_of box26864_10_checked box26864_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26864_12_checked box26864_13_checked) (CoherenceTree.withAngles_split_of box26864_14_checked box26864_15_checked))))

def case26864 : FaceCase 12 Order12.bounds tab12 where
  index := 26864
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bkl,clJ,cJK,dKLe,eGH,fHI,fIg",12,0x85000a1000a100014000400400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0x74d844,0x6c9e54,0x22063,0x45273,0x126de085,0x11b32695,0xb468a4,0xac2eb4]⟩
  orientation := row26864Orientation
  cuts := row26864Cuts
  tree := tree26864
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26864_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
