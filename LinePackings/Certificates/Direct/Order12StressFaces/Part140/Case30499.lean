module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Box11

/-! # Ordered-face row 30499

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30499 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30499_0) (.split (206004498580110) (box30499_1) (.split (206373934487043) (box30499_2) (box30499_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30499_4) (box30499_5)) (.split (207851678114774) (box30499_6) (box30499_7))) (.split (208959985835573) (.split (208590549928640) (box30499_8) (box30499_9)) (.split (209329421742506) (box30499_10) (box30499_11))))

theorem tree30499_checked : tree30499.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30499_0_checked (CoherenceTree.withAngles_split_of box30499_1_checked (CoherenceTree.withAngles_split_of box30499_2_checked box30499_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30499_4_checked box30499_5_checked) (CoherenceTree.withAngles_split_of box30499_6_checked box30499_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30499_8_checked box30499_9_checked) (CoherenceTree.withAngles_split_of box30499_10_checked box30499_11_checked))))

def case30499 : FaceCase 12 Order12.bounds tab12 where
  index := 30499
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,bIlc,clKh,cgKd,dKF,dLe,eGHI,fJg",12,0x205000a84000140084041400401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xa8d1025,0x9ac1635,0x659444,0x39843,0x5dda54,0x35e53,0x855c64,0x12bae065,0x7d2274,0x1155a675,0x146de485,0x13b32a95,0x3aac3,0x51ed3]⟩
  orientation := row30499Orientation
  cuts := row30499Cuts
  tree := tree30499
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30499_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
