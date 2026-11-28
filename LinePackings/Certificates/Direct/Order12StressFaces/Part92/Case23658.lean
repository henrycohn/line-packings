module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Box11

/-! # Ordered-face row 23658

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23658 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box23658_0) (.split (206004498580110) (box23658_1) (.split (206373934487043) (box23658_2) (box23658_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23658_4) (box23658_5)) (.split (207851678114774) (box23658_6) (box23658_7))) (.split (208959985835573) (.split (208590549928640) (box23658_8) (box23658_9)) (.split (209329421742506) (box23658_10) (box23658_11))))

theorem tree23658_checked : tree23658.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23658_0_checked (CoherenceTree.withAngles_split_of box23658_1_checked (CoherenceTree.withAngles_split_of box23658_2_checked box23658_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23658_4_checked box23658_5_checked) (CoherenceTree.withAngles_split_of box23658_6_checked box23658_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23658_8_checked box23658_9_checked) (CoherenceTree.withAngles_split_of box23658_10_checked box23658_11_checked))))

def case23658 : FaceCase 12 Order12.bounds tab12 where
  index := 23658
  code := ⟨"12 bcd,adef,afgh,aijb,bkHl,blgc,cfJ,cKEi,dhL,dGk,ejH,eIf",12,0x81401204002040404008410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x31443,0xeacd845,0x2da53,0xd951e55,0x24d5de066,0x236532676,0xb45e84,0x3e883,0x55c93,0x742e94]⟩
  orientation := row23658Orientation
  cuts := row23658Cuts
  tree := tree23658
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23658_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
