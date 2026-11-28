module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box13

/-! # Ordered-face row 23926

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23926 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box23926_0) (box23926_1)) (.split (206004498580110) (.split (205635062673177) (box23926_2) (box23926_3)) (.split (206373934487043) (box23926_4) (box23926_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23926_6) (box23926_7)) (.split (207851678114774) (box23926_8) (box23926_9))) (.split (208959985835573) (.split (208590549928640) (box23926_10) (box23926_11)) (.split (209329421742506) (box23926_12) (box23926_13))))

theorem tree23926_checked : tree23926.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23926_0_checked box23926_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23926_2_checked box23926_3_checked) (CoherenceTree.withAngles_split_of box23926_4_checked box23926_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23926_6_checked box23926_7_checked) (CoherenceTree.withAngles_split_of box23926_8_checked box23926_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23926_10_checked box23926_11_checked) (CoherenceTree.withAngles_split_of box23926_12_checked box23926_13_checked))))

def case23926 : FaceCase 12 Order12.bounds tab12 where
  index := 23926
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blgc,cflJ,cKi,dhL,dGk,ejH,eIgf",12,0x85401204002040404000410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x31443,0xeacd845,0x2da53,0xd951e55,0x126de065,0x11b32675,0x168be885,0x15742e95,0x32ca3,0x5dab3]⟩
  orientation := row23926Orientation
  cuts := row23926Cuts
  tree := tree23926
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23926_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
