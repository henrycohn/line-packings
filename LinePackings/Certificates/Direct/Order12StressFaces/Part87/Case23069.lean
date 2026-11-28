module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Box11

/-! # Ordered-face row 23069

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23069 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box23069_0) (.split (206004498580110) (box23069_1) (.split (206373934487043) (box23069_2) (box23069_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23069_4) (box23069_5)) (.split (207851678114774) (box23069_6) (box23069_7))) (.split (208959985835573) (.split (208590549928640) (box23069_8) (box23069_9)) (.split (209329421742506) (box23069_10) (box23069_11))))

theorem tree23069_checked : tree23069.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23069_0_checked (CoherenceTree.withAngles_split_of box23069_1_checked (CoherenceTree.withAngles_split_of box23069_2_checked box23069_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23069_4_checked box23069_5_checked) (CoherenceTree.withAngles_split_of box23069_6_checked box23069_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23069_8_checked box23069_9_checked) (CoherenceTree.withAngles_split_of box23069_10_checked box23069_11_checked))))

def case23069 : FaceCase 12 Order12.bounds tab12 where
  index := 23069
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJ,cJK,dKL,dGHe,eHIl,fkIg",12,0x485000a0400a140004000400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0x74d844,0x5dda54,0x6c9e54,0x126de065,0x11b32675,0xa3e484,0x9baa94,0x5eb03,0x52d13]⟩
  orientation := row23069Orientation
  cuts := row23069Cuts
  tree := tree23069
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23069_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
