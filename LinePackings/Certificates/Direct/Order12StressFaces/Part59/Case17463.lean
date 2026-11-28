module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Box10

/-! # Ordered-face row 17463

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17463 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17463_0) (.split (206004498580110) (box17463_1) (box17463_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17463_3) (box17463_4)) (.split (207851678114774) (box17463_5) (box17463_6))) (.split (208959985835573) (.split (208590549928640) (box17463_7) (box17463_8)) (.split (209329421742506) (box17463_9) (box17463_10))))

theorem tree17463_checked : tree17463.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17463_0_checked (CoherenceTree.withAngles_split_of box17463_1_checked box17463_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17463_3_checked box17463_4_checked) (CoherenceTree.withAngles_split_of box17463_5_checked box17463_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17463_7_checked box17463_8_checked) (CoherenceTree.withAngles_split_of box17463_9_checked box17463_10_checked))))

def case17463 : FaceCase 12 Order12.bounds tab12 where
  index := 17463
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIJ,cJKh,cgL,dLF,dFG,eGl,ekHI",12,0x4a0400084002840084040400411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x1146c8c26,0xf3655236,0x64d444,0x39843,0x5c9a54,0x35e53,0x92e064,0x8aa674,0x5a883,0x546c84,0xbc1694,0x56e93,0x75eac4,0xa59ed4]⟩
  orientation := row17463Orientation
  cuts := row17463Cuts
  tree := tree17463
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17463_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
