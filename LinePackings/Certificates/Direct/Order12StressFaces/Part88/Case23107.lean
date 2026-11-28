module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Box15

/-! # Ordered-face row 23107

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23107 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23107_0) (box23107_1)) (.split (204896190859312) (box23107_2) (box23107_3))) (.split (206004498580110) (.split (205635062673177) (box23107_4) (box23107_5)) (.split (206373934487043) (box23107_6) (box23107_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23107_8) (box23107_9)) (.split (207851678114774) (box23107_10) (box23107_11))) (.split (208959985835573) (.split (208590549928640) (box23107_12) (box23107_13)) (.split (209329421742506) (box23107_14) (box23107_15))))

theorem tree23107_checked : tree23107.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23107_0_checked box23107_1_checked) (CoherenceTree.withAngles_split_of box23107_2_checked box23107_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23107_4_checked box23107_5_checked) (CoherenceTree.withAngles_split_of box23107_6_checked box23107_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23107_8_checked box23107_9_checked) (CoherenceTree.withAngles_split_of box23107_10_checked box23107_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23107_12_checked box23107_13_checked) (CoherenceTree.withAngles_split_of box23107_14_checked box23107_15_checked))))

def case23107 : FaceCase 12 Order12.bounds tab12 where
  index := 23107
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blgc,cfJ,cKi,dhL,dGe,eHl,fkI",12,0x481000204002140404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x31443,0x1d54cd846,0x2da53,0x1b2451e56,0x24d5de066,0x236532676,0x85eae4,0xa5a2f4]⟩
  orientation := row23107Orientation
  cuts := row23107Cuts
  tree := tree23107
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
