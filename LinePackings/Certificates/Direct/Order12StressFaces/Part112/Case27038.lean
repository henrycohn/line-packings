module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Box15

/-! # Ordered-face row 27038

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27038 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27038_0) (box27038_1)) (.split (204896190859312) (box27038_2) (box27038_3))) (.split (206004498580110) (.split (205635062673177) (box27038_4) (box27038_5)) (.split (206373934487043) (box27038_6) (box27038_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27038_8) (box27038_9)) (.split (207851678114774) (box27038_10) (box27038_11))) (.split (208959985835573) (.split (208590549928640) (box27038_12) (box27038_13)) (.split (209329421742506) (box27038_14) (box27038_15))))

theorem tree27038_checked : tree27038.withAngles row27038Pattern row27038Orientation.signs row27038Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27038_0_checked box27038_1_checked) (CoherenceTree.withAngles_split_of box27038_2_checked box27038_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27038_4_checked box27038_5_checked) (CoherenceTree.withAngles_split_of box27038_6_checked box27038_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27038_8_checked box27038_9_checked) (CoherenceTree.withAngles_split_of box27038_10_checked box27038_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27038_12_checked box27038_13_checked) (CoherenceTree.withAngles_split_of box27038_14_checked box27038_15_checked))))

def case27038 : FaceCase 12 Order12.bounds tab12 where
  index := 27038
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bkl,clJh,cgJK,dKL,eGH,fHI,fIg",12,0x85000a1000a100004040400400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0x39843,0x35e53,0x1126de066,0x23664d276,0xb468a4,0xac2eb4,0x3a6c3,0x49ed3]⟩
  orientation := row27038Orientation
  cuts := row27038Cuts
  tree := tree27038
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27038_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
