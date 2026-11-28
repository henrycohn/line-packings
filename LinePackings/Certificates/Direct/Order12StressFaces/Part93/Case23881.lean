module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Box15

/-! # Ordered-face row 23881

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23881 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23881_0) (box23881_1)) (.split (204896190859312) (box23881_2) (box23881_3))) (.split (206004498580110) (.split (205635062673177) (box23881_4) (box23881_5)) (.split (206373934487043) (box23881_6) (box23881_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23881_8) (box23881_9)) (.split (207851678114774) (box23881_10) (box23881_11))) (.split (208959985835573) (.split (208590549928640) (box23881_12) (box23881_13)) (.split (209329421742506) (box23881_14) (box23881_15))))

theorem tree23881_checked : tree23881.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23881_0_checked box23881_1_checked) (CoherenceTree.withAngles_split_of box23881_2_checked box23881_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23881_4_checked box23881_5_checked) (CoherenceTree.withAngles_split_of box23881_6_checked box23881_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23881_8_checked box23881_9_checked) (CoherenceTree.withAngles_split_of box23881_10_checked box23881_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23881_12_checked box23881_13_checked) (CoherenceTree.withAngles_split_of box23881_14_checked box23881_15_checked))))

def case23881 : FaceCase 12 Order12.bounds tab12 where
  index := 23881
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cfJ,cKi,dhL,dGk,ejH,eIf",12,0x81401204002040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x31443,0xeacd845,0x2da53,0xd951e55,0x24d5de066,0x236532676,0x168be885,0x15742e95]⟩
  orientation := row23881Orientation
  cuts := row23881Cuts
  tree := tree23881
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23881_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
