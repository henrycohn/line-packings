module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box15

/-! # Ordered-face row 30493

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30493 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30493_0) (box30493_1)) (.split (204896190859312) (box30493_2) (box30493_3))) (.split (206004498580110) (.split (205635062673177) (box30493_4) (box30493_5)) (.split (206373934487043) (box30493_6) (box30493_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30493_8) (box30493_9)) (.split (207851678114774) (box30493_10) (box30493_11))) (.split (208959985835573) (.split (208590549928640) (box30493_12) (box30493_13)) (.split (209329421742506) (box30493_14) (box30493_15))))

theorem tree30493_checked : tree30493.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30493_0_checked box30493_1_checked) (CoherenceTree.withAngles_split_of box30493_2_checked box30493_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30493_4_checked box30493_5_checked) (CoherenceTree.withAngles_split_of box30493_6_checked box30493_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30493_8_checked box30493_9_checked) (CoherenceTree.withAngles_split_of box30493_10_checked box30493_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30493_12_checked box30493_13_checked) (CoherenceTree.withAngles_split_of box30493_14_checked box30493_15_checked))))

def case30493 : FaceCase 12 Order12.bounds tab12 where
  index := 30493
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,bIgc,cfJl,cld,dKF,dGe,eLI,gKh",12,0x814000804002140084001410401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xa8d1025,0x9ac1635,0x31443,0x759844,0x2da53,0x6dde54,0x10ad9c65,0x126ae065,0xfbd2275,0x11532675,0x14bb6485,0x1365aa95]⟩
  orientation := row30493Orientation
  cuts := row30493Cuts
  tree := tree30493
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30493_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
