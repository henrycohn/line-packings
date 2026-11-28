module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box15

/-! # Ordered-face row 27641

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27641 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27641_0) (box27641_1)) (.split (204896190859312) (box27641_2) (box27641_3))) (.split (206004498580110) (.split (205635062673177) (box27641_4) (box27641_5)) (.split (206373934487043) (box27641_6) (box27641_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27641_8) (box27641_9)) (.split (207851678114774) (box27641_10) (box27641_11))) (.split (208959985835573) (.split (208590549928640) (box27641_12) (box27641_13)) (.split (209329421742506) (box27641_14) (box27641_15))))

theorem tree27641_checked : tree27641.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27641_0_checked box27641_1_checked) (CoherenceTree.withAngles_split_of box27641_2_checked box27641_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27641_4_checked box27641_5_checked) (CoherenceTree.withAngles_split_of box27641_6_checked box27641_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27641_8_checked box27641_9_checked) (CoherenceTree.withAngles_split_of box27641_10_checked box27641_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27641_12_checked box27641_13_checked) (CoherenceTree.withAngles_split_of box27641_14_checked box27641_15_checked))))

def case27641 : FaceCase 12 Order12.bounds tab12 where
  index := 27641
  code := ⟨"12 bcd,adef,agh,aijb,bjGk,bkl,clE,cKi,dhj,diLe,eHf,fJg",12,0x205000214010140404000408400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xeaa5845,0xd451e55,0x4a063,0x46673,0x6de484,0x9d9894,0x2d38be8a6,0x2ae84aeb6]⟩
  orientation := row27641Orientation
  cuts := row27641Cuts
  tree := tree27641
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27641_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
