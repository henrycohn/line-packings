module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Box15

/-! # Ordered-face row 22938

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22938 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box22938_0) (box22938_1)) (.split (204896190859312) (box22938_2) (box22938_3))) (.split (206004498580110) (.split (205635062673177) (box22938_4) (box22938_5)) (.split (206373934487043) (box22938_6) (box22938_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22938_8) (box22938_9)) (.split (207851678114774) (box22938_10) (box22938_11))) (.split (208959985835573) (.split (208590549928640) (box22938_12) (box22938_13)) (.split (209329421742506) (box22938_14) (box22938_15))))

theorem tree22938_checked : tree22938.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22938_0_checked box22938_1_checked) (CoherenceTree.withAngles_split_of box22938_2_checked box22938_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22938_4_checked box22938_5_checked) (CoherenceTree.withAngles_split_of box22938_6_checked box22938_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22938_8_checked box22938_9_checked) (CoherenceTree.withAngles_split_of box22938_10_checked box22938_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22938_12_checked box22938_13_checked) (CoherenceTree.withAngles_split_of box22938_14_checked box22938_15_checked))))

def case22938 : FaceCase 12 Order12.bounds tab12 where
  index := 22938
  code := ⟨"12 bcd,adef,afgh,aijb,bjk,bgc,cfIl,clK,dKG,dLe,eHI,gJh",12,0x214000a04000140204000410401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x14c8d1026,0x3cd234,0x135835636,0x31443,0x759844,0x2da53,0x6dde54,0x12bb6065,0x1165a675,0x147de485,0x13b3aa95]⟩
  orientation := row22938Orientation
  cuts := row22938Cuts
  tree := tree22938
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22938_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
