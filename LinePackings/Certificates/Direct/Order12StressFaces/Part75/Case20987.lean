module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15

/-! # Ordered-face row 20987

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree20987 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box20987_0) (box20987_1)) (.split (204896190859312) (box20987_2) (box20987_3))) (.split (206004498580110) (.split (205635062673177) (box20987_4) (box20987_5)) (.split (206373934487043) (box20987_6) (box20987_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box20987_8) (box20987_9)) (.split (207851678114774) (box20987_10) (box20987_11))) (.split (208959985835573) (.split (208590549928640) (box20987_12) (box20987_13)) (.split (209329421742506) (box20987_14) (box20987_15))))

theorem tree20987_checked : tree20987.withAngles row20987Pattern row20987Orientation.signs row20987Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20987_0_checked box20987_1_checked) (CoherenceTree.withAngles_split_of box20987_2_checked box20987_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20987_4_checked box20987_5_checked) (CoherenceTree.withAngles_split_of box20987_6_checked box20987_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20987_8_checked box20987_9_checked) (CoherenceTree.withAngles_split_of box20987_10_checked box20987_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box20987_12_checked box20987_13_checked) (CoherenceTree.withAngles_split_of box20987_14_checked box20987_15_checked))))

def case20987 : FaceCase 12 Order12.bounds tab12 where
  index := 20987
  code := ⟨"12 bcd,adef,afgh,aieb,bdGH,bjc,ckE,cEl,dlK,fLk,gjI,hJi",12,0x250001840000400004008408401444145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x20c23,0x152bbd026,0x1d233,0x12eb4d636,0xca49445,0x725844,0xb9d5a55,0x6a1e54,0x86d6065,0x11a31275,0xaced04,0xbca914]⟩
  orientation := row20987Orientation
  cuts := row20987Cuts
  tree := tree20987
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree20987_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
