module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15

/-! # Ordered-face row 23817

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23817 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23817_0) (box23817_1)) (.split (204896190859312) (box23817_2) (box23817_3))) (.split (206004498580110) (.split (205635062673177) (box23817_4) (box23817_5)) (.split (206373934487043) (box23817_6) (box23817_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23817_8) (box23817_9)) (.split (207851678114774) (box23817_10) (box23817_11))) (.split (208959985835573) (.split (208590549928640) (box23817_12) (box23817_13)) (.split (209329421742506) (box23817_14) (box23817_15))))

theorem tree23817_checked : tree23817.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23817_0_checked box23817_1_checked) (CoherenceTree.withAngles_split_of box23817_2_checked box23817_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23817_4_checked box23817_5_checked) (CoherenceTree.withAngles_split_of box23817_6_checked box23817_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23817_8_checked box23817_9_checked) (CoherenceTree.withAngles_split_of box23817_10_checked box23817_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23817_12_checked box23817_13_checked) (CoherenceTree.withAngles_split_of box23817_14_checked box23817_15_checked))))

def case23817 : FaceCase 12 Order12.bounds tab12 where
  index := 23817
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cflJ,cKi,dhL,dGk,ejH,eIg",12,0x84401204002040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0xa659025,0x79d5235,0x9bb5635,0x31443,0xeacd845,0x2da53,0xd951e55,0x126de065,0x11b32675,0x168be885,0x15742e95]⟩
  orientation := row23817Orientation
  cuts := row23817Cuts
  tree := tree23817
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23817_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
