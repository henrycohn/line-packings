module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15

/-! # Ordered-face row 27034

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27034 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27034_0) (box27034_1)) (.split (204896190859312) (box27034_2) (box27034_3))) (.split (206004498580110) (.split (205635062673177) (box27034_4) (box27034_5)) (.split (206373934487043) (box27034_6) (box27034_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27034_8) (box27034_9)) (.split (207851678114774) (box27034_10) (box27034_11))) (.split (208959985835573) (.split (208590549928640) (box27034_12) (box27034_13)) (.split (209329421742506) (box27034_14) (box27034_15))))

theorem tree27034_checked : tree27034.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27034_0_checked box27034_1_checked) (CoherenceTree.withAngles_split_of box27034_2_checked box27034_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27034_4_checked box27034_5_checked) (CoherenceTree.withAngles_split_of box27034_6_checked box27034_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27034_8_checked box27034_9_checked) (CoherenceTree.withAngles_split_of box27034_10_checked box27034_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27034_12_checked box27034_13_checked) (CoherenceTree.withAngles_split_of box27034_14_checked box27034_15_checked))))

def case27034 : FaceCase 12 Order12.bounds tab12 where
  index := 27034
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bkl,clJ,cJK,dKL,eGH,fHI,fIg",12,0x85000a1000a100004000400400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0x74d844,0x6c9e54,0x1126de066,0x23664d276,0xb468a4,0xac2eb4]⟩
  orientation := row27034Orientation
  cuts := row27034Cuts
  tree := tree27034
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27034_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
