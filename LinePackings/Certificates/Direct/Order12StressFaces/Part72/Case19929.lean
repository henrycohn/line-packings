module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14

/-! # Ordered-face row 19929

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19929 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box19929_0) (.split (204896190859312) (box19929_1) (box19929_2))) (.split (206004498580110) (.split (205635062673177) (box19929_3) (box19929_4)) (.split (206373934487043) (box19929_5) (box19929_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box19929_7) (box19929_8)) (.split (207851678114774) (box19929_9) (box19929_10))) (.split (208959985835573) (.split (208590549928640) (box19929_11) (box19929_12)) (.split (209329421742506) (box19929_13) (box19929_14))))

theorem tree19929_checked : tree19929.withAngles row19929Pattern row19929Orientation.signs row19929Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19929_0_checked (CoherenceTree.withAngles_split_of box19929_1_checked box19929_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19929_3_checked box19929_4_checked) (CoherenceTree.withAngles_split_of box19929_5_checked box19929_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19929_7_checked box19929_8_checked) (CoherenceTree.withAngles_split_of box19929_9_checked box19929_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19929_11_checked box19929_12_checked) (CoherenceTree.withAngles_split_of box19929_13_checked box19929_14_checked))))

def case19929 : FaceCase 12 Order12.bounds tab12 where
  index := 19929
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,cJK,dKi,dhLj,eiG,eGHl,fkI",12,0x481000284012100404001000401404145,[0x228404,0xceab0806,0x8c03,0x1c613,0x1aca14,0xada3ce16,0x8940c25,0xab51025,0x78cd235,0x9add635,0x1938d9446,0x177849a56,0x41c63,0x3e273,0xa36484,0x9b2a94,0x85eae4,0xa5a2f4]⟩
  orientation := row19929Orientation
  cuts := row19929Cuts
  tree := tree19929
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
