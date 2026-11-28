module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box31

/-! # Ordered-face row 23860

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23860 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (.split (203972601091980) (box23860_0) (box23860_1)) (.split (204342036998912) (box23860_2) (box23860_3))) (.split (204896190859312) (.split (204711472905845) (box23860_4) (box23860_5)) (.split (205080908812778) (box23860_6) (box23860_7)))) (.split (206004498580110) (.split (205635062673177) (.split (205450344719711) (box23860_8) (box23860_9)) (.split (205819780626643) (box23860_10) (box23860_11))) (.split (206373934487043) (.split (206189216533576) (box23860_12) (box23860_13)) (.split (206558652440509) (box23860_14) (box23860_15))))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (.split (206928088347442) (box23860_16) (box23860_17)) (.split (207297524254374) (box23860_18) (box23860_19))) (.split (207851678114774) (.split (207666960161307) (box23860_20) (box23860_21)) (.split (208036396068240) (box23860_22) (box23860_23)))) (.split (208959985835573) (.split (208590549928640) (.split (208405831975173) (box23860_24) (box23860_25)) (.split (208775267882106) (box23860_26) (box23860_27))) (.split (209329421742506) (.split (209144703789039) (box23860_28) (box23860_29)) (.split (209514139695972) (box23860_30) (box23860_31)))))

theorem tree23860_checked : tree23860.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_0_checked box23860_1_checked) (CoherenceTree.withAngles_split_of box23860_2_checked box23860_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_4_checked box23860_5_checked) (CoherenceTree.withAngles_split_of box23860_6_checked box23860_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_8_checked box23860_9_checked) (CoherenceTree.withAngles_split_of box23860_10_checked box23860_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_12_checked box23860_13_checked) (CoherenceTree.withAngles_split_of box23860_14_checked box23860_15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_16_checked box23860_17_checked) (CoherenceTree.withAngles_split_of box23860_18_checked box23860_19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_20_checked box23860_21_checked) (CoherenceTree.withAngles_split_of box23860_22_checked box23860_23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_24_checked box23860_25_checked) (CoherenceTree.withAngles_split_of box23860_26_checked box23860_27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23860_28_checked box23860_29_checked) (CoherenceTree.withAngles_split_of box23860_30_checked box23860_31_checked)))))

def case23860 : FaceCase 12 Order12.bounds tab12 where
  index := 23860
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,blc,clJ,cKi,dhL,dGk,ejH,eIgf",12,0x85401204002040404000400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x659444,0xeacd845,0x5dda54,0xd951e55,0x126de065,0x11b32675,0x168be885,0x15742e95]⟩
  orientation := row23860Orientation
  cuts := row23860Cuts
  tree := tree23860
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23860_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
