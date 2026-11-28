module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Box12

/-! # Ordered-face row 19551

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19551 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box19551_0) (.split (204896190859312) (box19551_1) (box19551_2))) (.split (206004498580110) (.split (205635062673177) (box19551_3) (box19551_4)) (.split (206373934487043) (box19551_5) (box19551_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box19551_7) (box19551_8)) (.split (207851678114774) (box19551_9) (box19551_10))) (.split (208959985835573) (box19551_11) (box19551_12)))

theorem tree19551_checked : tree19551.withAngles row19551Pattern row19551Orientation.signs row19551Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19551_0_checked (CoherenceTree.withAngles_split_of box19551_1_checked box19551_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19551_3_checked box19551_4_checked) (CoherenceTree.withAngles_split_of box19551_5_checked box19551_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19551_7_checked box19551_8_checked) (CoherenceTree.withAngles_split_of box19551_9_checked box19551_10_checked)) (CoherenceTree.withAngles_split_of box19551_11_checked box19551_12_checked)))

def case19551 : FaceCase 12 Order12.bounds tab12 where
  index := 19551
  code := ⟨"12 bcd,adef,afg,ahib,bjGk,bklc,cJEh,dgKi,dhL,eLG,eHf,fIJ",12,0x281000214002100404041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x112bc0c26,0x551024,0xf1b4d236,0x4d5634,0xc9d9445,0xbbc9a55,0x41c63,0x3e273,0xa3da84,0x36483,0x4d893,0x63aa94,0x168be8a5,0x15742eb5]⟩
  orientation := row19551Orientation
  cuts := row19551Cuts
  tree := tree19551
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19551_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
