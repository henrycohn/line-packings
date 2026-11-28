module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17459Box09

/-! # Ordered-face row 17459

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17459 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box17459_0) (box17459_1)) (.split (206004498580110) (box17459_2) (box17459_3))) (.split (208221114021707) (.split (207482242207841) (box17459_4) (box17459_5)) (.split (208959985835573) (.split (208590549928640) (box17459_6) (box17459_7)) (.split (209329421742506) (box17459_8) (box17459_9))))

theorem tree17459_checked : tree17459.withAngles row17459Pattern row17459Orientation.signs row17459Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17459_0_checked box17459_1_checked) (CoherenceTree.withAngles_split_of box17459_2_checked box17459_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17459_4_checked box17459_5_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17459_6_checked box17459_7_checked) (CoherenceTree.withAngles_split_of box17459_8_checked box17459_9_checked))))

def case17459 : FaceCase 12 Order12.bounds tab12 where
  index := 17459
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIJ,cJK,cKL,dLFj,diFG,eGH,eHI",12,0xa0400284012840084000400411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x1146c8c26,0xf3655236,0x64d444,0x755844,0x5c9a54,0x6d1e54,0x4a063,0x46673,0xb3e884,0x546c84,0xbc1694,0xabae94,0x4e2a3,0x424b3]⟩
  orientation := row17459Orientation
  cuts := row17459Cuts
  tree := tree17459
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17459_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
