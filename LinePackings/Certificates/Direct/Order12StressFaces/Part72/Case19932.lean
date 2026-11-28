module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Box13

/-! # Ordered-face row 19932

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19932 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box19932_0) (box19932_1)) (.split (206004498580110) (.split (205635062673177) (box19932_2) (box19932_3)) (.split (206373934487043) (box19932_4) (box19932_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box19932_6) (box19932_7)) (.split (207851678114774) (box19932_8) (box19932_9))) (.split (208959985835573) (.split (208590549928640) (box19932_10) (box19932_11)) (.split (209329421742506) (box19932_12) (box19932_13))))

theorem tree19932_checked : tree19932.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19932_0_checked box19932_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19932_2_checked box19932_3_checked) (CoherenceTree.withAngles_split_of box19932_4_checked box19932_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19932_6_checked box19932_7_checked) (CoherenceTree.withAngles_split_of box19932_8_checked box19932_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19932_10_checked box19932_11_checked) (CoherenceTree.withAngles_split_of box19932_12_checked box19932_13_checked))))

def case19932 : FaceCase 12 Order12.bounds tab12 where
  index := 19932
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,cJKh,dgK,dLj,eiG,eGHl,fkI",12,0x481000284012100004041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0xab51025,0x78cd235,0x9add635,0x1938d9446,0x177849a56,0x10bd5c65,0xfa5a275,0xa36484,0x9b2a94,0x3aac3,0x51ed3]⟩
  orientation := row19932Orientation
  cuts := row19932Cuts
  tree := tree19932
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19932_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
