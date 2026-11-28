module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Box15

/-! # Ordered-face row 27061

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27061 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27061_0) (box27061_1)) (.split (204896190859312) (box27061_2) (box27061_3))) (.split (206004498580110) (.split (205635062673177) (box27061_4) (box27061_5)) (.split (206373934487043) (box27061_6) (box27061_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27061_8) (box27061_9)) (.split (207851678114774) (box27061_10) (box27061_11))) (.split (208959985835573) (.split (208590549928640) (box27061_12) (box27061_13)) (.split (209329421742506) (box27061_14) (box27061_15))))

theorem tree27061_checked : tree27061.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27061_0_checked box27061_1_checked) (CoherenceTree.withAngles_split_of box27061_2_checked box27061_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27061_4_checked box27061_5_checked) (CoherenceTree.withAngles_split_of box27061_6_checked box27061_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27061_8_checked box27061_9_checked) (CoherenceTree.withAngles_split_of box27061_10_checked box27061_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27061_12_checked box27061_13_checked) (CoherenceTree.withAngles_split_of box27061_14_checked box27061_15_checked))))

def case27061 : FaceCase 12 Order12.bounds tab12 where
  index := 27061
  code := ⟨"12 bcd,adef,agh,aieb,bdjGk,bkl,clE,cKi,dhj,eiL,eHf,fJg",12,0x205000214010100404000408400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0xeaa5845,0xd451e55,0x44a064,0x8cd274,0x6de484,0x9d9894,0x2d38be8a6,0x2ae84aeb6]⟩
  orientation := row27061Orientation
  cuts := row27061Cuts
  tree := tree27061
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27061_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
