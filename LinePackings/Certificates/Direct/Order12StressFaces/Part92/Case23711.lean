module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Box14

/-! # Ordered-face row 23711

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23711 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box23711_0) (.split (204896190859312) (box23711_1) (box23711_2))) (.split (206004498580110) (.split (205635062673177) (box23711_3) (box23711_4)) (.split (206373934487043) (box23711_5) (box23711_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23711_7) (box23711_8)) (.split (207851678114774) (box23711_9) (box23711_10))) (.split (208959985835573) (.split (208590549928640) (box23711_11) (box23711_12)) (.split (209329421742506) (box23711_13) (box23711_14))))

theorem tree23711_checked : tree23711.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23711_0_checked (CoherenceTree.withAngles_split_of box23711_1_checked box23711_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23711_3_checked box23711_4_checked) (CoherenceTree.withAngles_split_of box23711_5_checked box23711_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23711_7_checked box23711_8_checked) (CoherenceTree.withAngles_split_of box23711_9_checked box23711_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23711_11_checked box23711_12_checked) (CoherenceTree.withAngles_split_of box23711_13_checked box23711_14_checked))))

def case23711 : FaceCase 12 Order12.bounds tab12 where
  index := 23711
  code := ⟨"12 bcd,adef,afgh,aijb,bkf,belc,cJK,cKi,dhL,dLG,eGH,fIJ",12,0x281000284002040404000400411404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x1146c8c26,0x29023,0xf3655236,0x25633,0xc9d9445,0x755844,0xbbc9a55,0x6d1e54,0x95e064,0x8da674,0x1568be886,0x2ae85d696]⟩
  orientation := row23711Orientation
  cuts := row23711Cuts
  tree := tree23711
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23711_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
