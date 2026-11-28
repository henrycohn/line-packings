module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Box11

/-! # Ordered-face row 23071

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23071 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box23071_0) (.split (206004498580110) (box23071_1) (.split (206373934487043) (box23071_2) (box23071_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23071_4) (box23071_5)) (.split (207851678114774) (box23071_6) (box23071_7))) (.split (208959985835573) (.split (208590549928640) (box23071_8) (box23071_9)) (.split (209329421742506) (box23071_10) (box23071_11))))

theorem tree23071_checked : tree23071.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23071_0_checked (CoherenceTree.withAngles_split_of box23071_1_checked (CoherenceTree.withAngles_split_of box23071_2_checked box23071_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23071_4_checked box23071_5_checked) (CoherenceTree.withAngles_split_of box23071_6_checked box23071_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23071_8_checked box23071_9_checked) (CoherenceTree.withAngles_split_of box23071_10_checked box23071_11_checked))))

def case23071 : FaceCase 12 Order12.bounds tab12 where
  index := 23071
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,blc,clJ,cKi,dhKL,dGe,eHIl,fkIg",12,0x485000a04002140404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0x1d54cd846,0x5dda54,0x1b2451e56,0x126de065,0x11b32675,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩
  orientation := row23071Orientation
  cuts := row23071Cuts
  tree := tree23071
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23071_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
