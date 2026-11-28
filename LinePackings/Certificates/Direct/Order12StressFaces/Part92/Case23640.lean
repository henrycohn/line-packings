module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Box13

/-! # Ordered-face row 23640

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23640 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box23640_0) (box23640_1)) (.split (206004498580110) (.split (205635062673177) (box23640_2) (box23640_3)) (.split (206373934487043) (box23640_4) (box23640_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23640_6) (box23640_7)) (.split (207851678114774) (box23640_8) (box23640_9))) (.split (208959985835573) (.split (208590549928640) (box23640_10) (box23640_11)) (.split (209329421742506) (box23640_12) (box23640_13))))

theorem tree23640_checked : tree23640.withAngles row23640Pattern row23640Orientation.signs row23640Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23640_0_checked box23640_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23640_2_checked box23640_3_checked) (CoherenceTree.withAngles_split_of box23640_4_checked box23640_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23640_6_checked box23640_7_checked) (CoherenceTree.withAngles_split_of box23640_8_checked box23640_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23640_10_checked box23640_11_checked) (CoherenceTree.withAngles_split_of box23640_12_checked box23640_13_checked))))

def case23640 : FaceCase 12 Order12.bounds tab12 where
  index := 23640
  code := ⟨"12 bcd,adef,afgh,aijb,bkHl,bgc,cflJ,cKEi,dhL,dGk,ejH,eIg",12,0x84401204002040404008410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0xa659025,0x79d5235,0x9bb5635,0x31443,0xeacd845,0x2da53,0xd951e55,0x126de065,0x11b32675,0xb45e84,0x3e883,0x55c93,0x742e94]⟩
  orientation := row23640Orientation
  cuts := row23640Cuts
  tree := tree23640
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23640_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
