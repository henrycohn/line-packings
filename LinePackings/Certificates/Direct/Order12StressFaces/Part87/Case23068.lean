module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15

/-! # Ordered-face row 23068

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23068 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23068_0) (box23068_1)) (.split (204896190859312) (box23068_2) (box23068_3))) (.split (206004498580110) (.split (205635062673177) (box23068_4) (box23068_5)) (.split (206373934487043) (box23068_6) (box23068_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23068_8) (box23068_9)) (.split (207851678114774) (box23068_10) (box23068_11))) (.split (208959985835573) (.split (208590549928640) (box23068_12) (box23068_13)) (.split (209329421742506) (box23068_14) (box23068_15))))

theorem tree23068_checked : tree23068.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23068_0_checked box23068_1_checked) (CoherenceTree.withAngles_split_of box23068_2_checked box23068_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23068_4_checked box23068_5_checked) (CoherenceTree.withAngles_split_of box23068_6_checked box23068_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23068_8_checked box23068_9_checked) (CoherenceTree.withAngles_split_of box23068_10_checked box23068_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23068_12_checked box23068_13_checked) (CoherenceTree.withAngles_split_of box23068_14_checked box23068_15_checked))))

def case23068 : FaceCase 12 Order12.bounds tab12 where
  index := 23068
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJ,cJK,dKL,dGHe,eHI,fIg",12,0x85000a0400a140004000400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x74d844,0x5dda54,0x6c9e54,0x126de065,0x11b32675,0xa3e484,0x9baa94]⟩
  orientation := row23068Orientation
  cuts := row23068Cuts
  tree := tree23068
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23068_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
