module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15

/-! # Ordered-face row 30498

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30498 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30498_0) (box30498_1)) (.split (204896190859312) (box30498_2) (box30498_3))) (.split (206004498580110) (.split (205635062673177) (box30498_4) (box30498_5)) (.split (206373934487043) (box30498_6) (box30498_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30498_8) (box30498_9)) (.split (207851678114774) (box30498_10) (box30498_11))) (.split (208959985835573) (.split (208590549928640) (box30498_12) (box30498_13)) (.split (209329421742506) (box30498_14) (box30498_15))))

theorem tree30498_checked : tree30498.withAngles row30498Pattern row30498Orientation.signs row30498Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30498_0_checked box30498_1_checked) (CoherenceTree.withAngles_split_of box30498_2_checked box30498_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30498_4_checked box30498_5_checked) (CoherenceTree.withAngles_split_of box30498_6_checked box30498_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30498_8_checked box30498_9_checked) (CoherenceTree.withAngles_split_of box30498_10_checked box30498_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30498_12_checked box30498_13_checked) (CoherenceTree.withAngles_split_of box30498_14_checked box30498_15_checked))))

def case30498 : FaceCase 12 Order12.bounds tab12 where
  index := 30498
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,bIlc,clK,cKd,dKF,dLe,eGHI,fJg",12,0x205000a84000140084001400401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xa8d1025,0x9ac1635,0x659444,0x755844,0x5dda54,0x6d1e54,0x855c64,0x12bae065,0x7d2274,0x1155a675,0x146de485,0x13b32a95]⟩
  orientation := row30498Orientation
  cuts := row30498Cuts
  tree := tree30498
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30498_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
