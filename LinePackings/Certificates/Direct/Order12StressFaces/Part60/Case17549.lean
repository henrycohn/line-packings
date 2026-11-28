module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box15

/-! # Ordered-face row 17549

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17549 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box17549_0) (box17549_1)) (.split (204896190859312) (box17549_2) (box17549_3))) (.split (206004498580110) (.split (205635062673177) (box17549_4) (box17549_5)) (.split (206373934487043) (box17549_6) (box17549_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17549_8) (box17549_9)) (.split (207851678114774) (box17549_10) (box17549_11))) (.split (208959985835573) (.split (208590549928640) (box17549_12) (box17549_13)) (.split (209329421742506) (box17549_14) (box17549_15))))

theorem tree17549_checked : tree17549.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17549_0_checked box17549_1_checked) (CoherenceTree.withAngles_split_of box17549_2_checked box17549_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17549_4_checked box17549_5_checked) (CoherenceTree.withAngles_split_of box17549_6_checked box17549_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17549_8_checked box17549_9_checked) (CoherenceTree.withAngles_split_of box17549_10_checked box17549_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17549_12_checked box17549_13_checked) (CoherenceTree.withAngles_split_of box17549_14_checked box17549_15_checked))))

def case17549 : FaceCase 12 Order12.bounds tab12 where
  index := 17549
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceg,cflJ,cKi,dhL,dGk,ejH,eIg",12,0x84401204002040404000410411004145,[0x4520405,0x6838805,0x8c03,0x1c613,0x34aca15,0x57c4e15,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x126de065,0x11b32675,0x168be885,0x532c84,0xbb5694,0x15742e95]⟩
  orientation := row17549Orientation
  cuts := row17549Cuts
  tree := tree17549
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17549_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
