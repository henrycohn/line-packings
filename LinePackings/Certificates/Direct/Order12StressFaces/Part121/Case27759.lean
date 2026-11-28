module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Box15

/-! # Ordered-face row 27759

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27759 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27759_0) (box27759_1)) (.split (204896190859312) (box27759_2) (box27759_3))) (.split (206004498580110) (.split (205635062673177) (box27759_4) (box27759_5)) (.split (206373934487043) (box27759_6) (box27759_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27759_8) (box27759_9)) (.split (207851678114774) (box27759_10) (box27759_11))) (.split (208959985835573) (.split (208590549928640) (box27759_12) (box27759_13)) (.split (209329421742506) (box27759_14) (box27759_15))))

theorem tree27759_checked : tree27759.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27759_0_checked box27759_1_checked) (CoherenceTree.withAngles_split_of box27759_2_checked box27759_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27759_4_checked box27759_5_checked) (CoherenceTree.withAngles_split_of box27759_6_checked box27759_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27759_8_checked box27759_9_checked) (CoherenceTree.withAngles_split_of box27759_10_checked box27759_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27759_12_checked box27759_13_checked) (CoherenceTree.withAngles_split_of box27759_14_checked box27759_15_checked))))

def case27759 : FaceCase 12 Order12.bounds tab12 where
  index := 27759
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bek,ckl,cEi,dhKL,dLe,fIg,gIJ",12,0x284000850000140404008400410404145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x448c24,0x29023,0x3cd234,0x25633,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0xaa45e85,0xe855695,0xb468c4,0xac2ed4]⟩
  orientation := row27759Orientation
  cuts := row27759Cuts
  tree := tree27759
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27759_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
