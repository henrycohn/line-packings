module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Box13

/-! # Ordered-face row 30376

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30376 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box30376_0) (box30376_1)) (.split (206004498580110) (.split (205635062673177) (box30376_2) (box30376_3)) (.split (206373934487043) (box30376_4) (box30376_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30376_6) (box30376_7)) (.split (207851678114774) (box30376_8) (box30376_9))) (.split (208959985835573) (.split (208590549928640) (box30376_10) (box30376_11)) (.split (209329421742506) (box30376_12) (box30376_13))))

theorem tree30376_checked : tree30376.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30376_0_checked box30376_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30376_2_checked box30376_3_checked) (CoherenceTree.withAngles_split_of box30376_4_checked box30376_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30376_6_checked box30376_7_checked) (CoherenceTree.withAngles_split_of box30376_8_checked box30376_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30376_10_checked box30376_11_checked) (CoherenceTree.withAngles_split_of box30376_12_checked box30376_13_checked))))

def case30376 : FaceCase 12 Order12.bounds tab12 where
  index := 30376
  code := ⟨"12 bcd,aef,afg,ahij,bjk,bIlc,clKh,dgKi,dhKF,dLe,eGHI,fJg",12,0x205000a84000140484041000401404045,[0x228404,0x6730805,0x2448c05,0x79a4615,0x1aca14,0x56bce15,0xa8d1025,0x9ac1635,0x659444,0x5dda54,0x41c63,0x12bae065,0x3e273,0x1155a675,0x146de485,0x13b32a95,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := row30376Orientation
  cuts := row30376Cuts
  tree := tree30376
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
