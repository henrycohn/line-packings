module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Box15

/-! # Ordered-face row 27121

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27121 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27121_0) (box27121_1)) (.split (204896190859312) (box27121_2) (box27121_3))) (.split (206004498580110) (.split (205635062673177) (box27121_4) (box27121_5)) (.split (206373934487043) (box27121_6) (box27121_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27121_8) (box27121_9)) (.split (207851678114774) (box27121_10) (box27121_11))) (.split (208959985835573) (.split (208590549928640) (box27121_12) (box27121_13)) (.split (209329421742506) (box27121_14) (box27121_15))))

theorem tree27121_checked : tree27121.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27121_0_checked box27121_1_checked) (CoherenceTree.withAngles_split_of box27121_2_checked box27121_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27121_4_checked box27121_5_checked) (CoherenceTree.withAngles_split_of box27121_6_checked box27121_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27121_8_checked box27121_9_checked) (CoherenceTree.withAngles_split_of box27121_10_checked box27121_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27121_12_checked box27121_13_checked) (CoherenceTree.withAngles_split_of box27121_14_checked box27121_15_checked))))

def case27121 : FaceCase 12 Order12.bounds tab12 where
  index := 27121
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bkg,cflJ,cJK,dLj,eiGH,eHlf,gkI",12,0x48400021401a100004000410400444145,[0x4628405,0x1a17ab8807,0x8c03,0x1c613,0x35b4a15,0x15f4b44e17,0x20c23,0x551024,0x1d233,0x4d5634,0x74d844,0x6c9e54,0x44a064,0x8cd274,0xa3e484,0x9baa94,0x65a8a4,0xaddab4,0x9c6cc4,0xbc24d4]⟩
  orientation := row27121Orientation
  cuts := row27121Cuts
  tree := tree27121
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
