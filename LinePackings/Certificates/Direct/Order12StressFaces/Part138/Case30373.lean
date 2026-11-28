module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box15

/-! # Ordered-face row 30373

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30373 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30373_0) (box30373_1)) (.split (204896190859312) (box30373_2) (box30373_3))) (.split (206004498580110) (.split (205635062673177) (box30373_4) (box30373_5)) (.split (206373934487043) (box30373_6) (box30373_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30373_8) (box30373_9)) (.split (207851678114774) (box30373_10) (box30373_11))) (.split (208959985835573) (.split (208590549928640) (box30373_12) (box30373_13)) (.split (209329421742506) (box30373_14) (box30373_15))))

theorem tree30373_checked : tree30373.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30373_0_checked box30373_1_checked) (CoherenceTree.withAngles_split_of box30373_2_checked box30373_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30373_4_checked box30373_5_checked) (CoherenceTree.withAngles_split_of box30373_6_checked box30373_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30373_8_checked box30373_9_checked) (CoherenceTree.withAngles_split_of box30373_10_checked box30373_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30373_12_checked box30373_13_checked) (CoherenceTree.withAngles_split_of box30373_14_checked box30373_15_checked))))

def case30373 : FaceCase 12 Order12.bounds tab12 where
  index := 30373
  code := ⟨"12 bcd,aef,afg,ahij,bjk,bHIc,clK,dKFi,dhFL,dLe,eGH,gIJ",12,0x284000284000140484021000401404045,[0x228404,0xceab0806,0x2448c05,0x79a4615,0x1aca14,0xada3ce16,0xa7d1025,0x9ab9635,0xcb45445,0xb85da55,0x41c63,0x95e064,0x3e273,0x8da674,0x146de485,0x13b32a95,0x45ea3,0x3a0b3]⟩
  orientation := row30373Orientation
  cuts := row30373Cuts
  tree := tree30373
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30373_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
