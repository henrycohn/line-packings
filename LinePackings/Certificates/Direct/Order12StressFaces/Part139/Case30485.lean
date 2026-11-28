module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15

/-! # Ordered-face row 30485

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30485 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30485_0) (box30485_1)) (.split (204896190859312) (box30485_2) (box30485_3))) (.split (206004498580110) (.split (205635062673177) (box30485_4) (box30485_5)) (.split (206373934487043) (box30485_6) (box30485_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30485_8) (box30485_9)) (.split (207851678114774) (box30485_10) (box30485_11))) (.split (208959985835573) (.split (208590549928640) (box30485_12) (box30485_13)) (.split (209329421742506) (box30485_14) (box30485_15))))

theorem tree30485_checked : tree30485.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30485_0_checked box30485_1_checked) (CoherenceTree.withAngles_split_of box30485_2_checked box30485_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30485_4_checked box30485_5_checked) (CoherenceTree.withAngles_split_of box30485_6_checked box30485_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30485_8_checked box30485_9_checked) (CoherenceTree.withAngles_split_of box30485_10_checked box30485_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30485_12_checked box30485_13_checked) (CoherenceTree.withAngles_split_of box30485_14_checked box30485_15_checked))))

def case30485 : FaceCase 12 Order12.bounds tab12 where
  index := 30485
  code := ⟨"12 bcd,aef,afgh,ahij,bjGk,bIlc,clEK,cKd,dKF,dLe,eGHI,fJg",12,0x205000a84000140084001408401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xa8d1025,0x9ac1635,0x659444,0x755844,0x5dda54,0x6d1e54,0x855c64,0x12bae065,0x7d2274,0x1155a675,0x51a83,0x6de484,0x9d9894,0x32a93]⟩
  orientation := row30485Orientation
  cuts := row30485Cuts
  tree := tree30485
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30485_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
