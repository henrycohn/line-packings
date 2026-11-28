module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Box13

/-! # Ordered-face row 23832

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23832 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box23832_0) (box23832_1)) (.split (206004498580110) (.split (205635062673177) (box23832_2) (box23832_3)) (.split (206373934487043) (box23832_4) (box23832_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23832_6) (box23832_7)) (.split (207851678114774) (box23832_8) (box23832_9))) (.split (208959985835573) (.split (208590549928640) (box23832_10) (box23832_11)) (.split (209329421742506) (box23832_12) (box23832_13))))

theorem tree23832_checked : tree23832.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23832_0_checked box23832_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23832_2_checked box23832_3_checked) (CoherenceTree.withAngles_split_of box23832_4_checked box23832_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23832_6_checked box23832_7_checked) (CoherenceTree.withAngles_split_of box23832_8_checked box23832_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23832_10_checked box23832_11_checked) (CoherenceTree.withAngles_split_of box23832_12_checked box23832_13_checked))))

def case23832 : FaceCase 12 Order12.bounds tab12 where
  index := 23832
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blc,cJK,cKi,dhLj,diLG,eGH,eIJf",12,0x281400284012040404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x559024,0xf3655236,0x4dd634,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x4a063,0x46673,0x168be885,0x15742e95,0x4af03,0x5a713]⟩
  orientation := row23832Orientation
  cuts := row23832Cuts
  tree := tree23832
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
