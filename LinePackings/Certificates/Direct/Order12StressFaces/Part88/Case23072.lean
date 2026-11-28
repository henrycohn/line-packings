module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15

/-! # Ordered-face row 23072

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23072 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23072_0) (box23072_1)) (.split (204896190859312) (box23072_2) (box23072_3))) (.split (206004498580110) (.split (205635062673177) (box23072_4) (box23072_5)) (.split (206373934487043) (box23072_6) (box23072_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23072_8) (box23072_9)) (.split (207851678114774) (box23072_10) (box23072_11))) (.split (208959985835573) (.split (208590549928640) (box23072_12) (box23072_13)) (.split (209329421742506) (box23072_14) (box23072_15))))

theorem tree23072_checked : tree23072.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23072_0_checked box23072_1_checked) (CoherenceTree.withAngles_split_of box23072_2_checked box23072_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23072_4_checked box23072_5_checked) (CoherenceTree.withAngles_split_of box23072_6_checked box23072_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23072_8_checked box23072_9_checked) (CoherenceTree.withAngles_split_of box23072_10_checked box23072_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23072_12_checked box23072_13_checked) (CoherenceTree.withAngles_split_of box23072_14_checked box23072_15_checked))))

def case23072 : FaceCase 12 Order12.bounds tab12 where
  index := 23072
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJ,cKi,dhL,dGe,eHl,fkIg",12,0x485000204002140404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0x1d54cd846,0x5dda54,0x1b2451e56,0x126de065,0x11b32675,0x85eae4,0xa5a2f4]⟩
  orientation := row23072Orientation
  cuts := row23072Cuts
  tree := tree23072
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
