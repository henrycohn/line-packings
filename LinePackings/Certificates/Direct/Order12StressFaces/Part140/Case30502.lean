module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box15

/-! # Ordered-face row 30502

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30502 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30502_0) (box30502_1)) (.split (204896190859312) (box30502_2) (box30502_3))) (.split (206004498580110) (.split (205635062673177) (box30502_4) (box30502_5)) (.split (206373934487043) (box30502_6) (box30502_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30502_8) (box30502_9)) (.split (207851678114774) (box30502_10) (box30502_11))) (.split (208959985835573) (.split (208590549928640) (box30502_12) (box30502_13)) (.split (209329421742506) (box30502_14) (box30502_15))))

theorem tree30502_checked : tree30502.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30502_0_checked box30502_1_checked) (CoherenceTree.withAngles_split_of box30502_2_checked box30502_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30502_4_checked box30502_5_checked) (CoherenceTree.withAngles_split_of box30502_6_checked box30502_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30502_8_checked box30502_9_checked) (CoherenceTree.withAngles_split_of box30502_10_checked box30502_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30502_12_checked box30502_13_checked) (CoherenceTree.withAngles_split_of box30502_14_checked box30502_15_checked))))

def case30502 : FaceCase 12 Order12.bounds tab12 where
  index := 30502
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,blgc,cfIJ,cKd,dLG,dGe,eHl,fkI",12,0x481000204002140204001410401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xab51025,0x9add635,0x31443,0x1d54cd846,0x2da53,0x1b2451e56,0x10bd5c65,0x936064,0xfa5a275,0x8b2674,0x646ca4,0xbc1ab4]⟩
  orientation := row30502Orientation
  cuts := row30502Cuts
  tree := tree30502
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30502_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
