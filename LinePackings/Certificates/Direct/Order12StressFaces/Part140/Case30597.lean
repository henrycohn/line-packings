module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15

/-! # Ordered-face row 30597

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30597 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30597_0) (box30597_1)) (.split (204896190859312) (box30597_2) (box30597_3))) (.split (206004498580110) (.split (205635062673177) (box30597_4) (box30597_5)) (.split (206373934487043) (box30597_6) (box30597_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30597_8) (box30597_9)) (.split (207851678114774) (box30597_10) (box30597_11))) (.split (208959985835573) (.split (208590549928640) (box30597_12) (box30597_13)) (.split (209329421742506) (box30597_14) (box30597_15))))

theorem tree30597_checked : tree30597.withAngles row30597Pattern row30597Orientation.signs row30597Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30597_0_checked box30597_1_checked) (CoherenceTree.withAngles_split_of box30597_2_checked box30597_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30597_4_checked box30597_5_checked) (CoherenceTree.withAngles_split_of box30597_6_checked box30597_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30597_8_checked box30597_9_checked) (CoherenceTree.withAngles_split_of box30597_10_checked box30597_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30597_12_checked box30597_13_checked) (CoherenceTree.withAngles_split_of box30597_14_checked box30597_15_checked))))

def case30597 : FaceCase 12 Order12.bounds tab12 where
  index := 30597
  code := ⟨"12 bcd,aef,afgh,aij,bjH,bkgc,cflh,cgEi,dhK,dLe,fIl,gkJ",12,0x604000810000140404048410401404045,[0x228404,0x6838805,0x2448c05,0x79a4615,0x1aca14,0x57c4e15,0x1548bd026,0x12e855636,0x31443,0x39843,0x2da53,0x35e53,0x12bd6065,0x11a5a675,0xf6de485,0x13b31c95,0x65a8a4,0xaddab4]⟩
  orientation := row30597Orientation
  cuts := row30597Cuts
  tree := tree30597
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30597_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
