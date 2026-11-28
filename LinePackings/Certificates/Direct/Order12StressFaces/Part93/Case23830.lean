module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box15

/-! # Ordered-face row 23830

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23830 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23830_0) (box23830_1)) (.split (204896190859312) (box23830_2) (box23830_3))) (.split (206004498580110) (.split (205635062673177) (box23830_4) (box23830_5)) (.split (206373934487043) (box23830_6) (box23830_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23830_8) (box23830_9)) (.split (207851678114774) (box23830_10) (box23830_11))) (.split (208959985835573) (.split (208590549928640) (box23830_12) (box23830_13)) (.split (209329421742506) (box23830_14) (box23830_15))))

theorem tree23830_checked : tree23830.withAngles row23830Pattern row23830Orientation.signs row23830Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23830_0_checked box23830_1_checked) (CoherenceTree.withAngles_split_of box23830_2_checked box23830_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23830_4_checked box23830_5_checked) (CoherenceTree.withAngles_split_of box23830_6_checked box23830_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23830_8_checked box23830_9_checked) (CoherenceTree.withAngles_split_of box23830_10_checked box23830_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23830_12_checked box23830_13_checked) (CoherenceTree.withAngles_split_of box23830_14_checked box23830_15_checked))))

def case23830 : FaceCase 12 Order12.bounds tab12 where
  index := 23830
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blc,cJK,cKi,dhL,dLG,eGH,eIJf",12,0x281400284002040404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x559024,0xf3655236,0x4dd634,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x95e064,0x8da674,0x168be885,0x15742e95]⟩
  orientation := row23830Orientation
  cuts := row23830Cuts
  tree := tree23830
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23830_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
