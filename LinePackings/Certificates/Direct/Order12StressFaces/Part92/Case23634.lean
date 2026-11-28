module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Box12

/-! # Ordered-face row 23634

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23634 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box23634_0) (box23634_1)) (.split (206004498580110) (box23634_2) (.split (206373934487043) (box23634_3) (box23634_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23634_5) (box23634_6)) (.split (207851678114774) (box23634_7) (box23634_8))) (.split (208959985835573) (.split (208590549928640) (box23634_9) (box23634_10)) (.split (209329421742506) (box23634_11) (box23634_12))))

theorem tree23634_checked : tree23634.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23634_0_checked box23634_1_checked) (CoherenceTree.withAngles_split_of box23634_2_checked (CoherenceTree.withAngles_split_of box23634_3_checked box23634_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23634_5_checked box23634_6_checked) (CoherenceTree.withAngles_split_of box23634_7_checked box23634_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23634_9_checked box23634_10_checked) (CoherenceTree.withAngles_split_of box23634_11_checked box23634_12_checked))))

def case23634 : FaceCase 12 Order12.bounds tab12 where
  index := 23634
  code := ⟨"12 bcd,adef,afgh,aijb,bkHl,bgc,cfIJ,cKEL,dLG,dGk,ejH,eHI",12,0xa0401204002040204008410401404145,[0x228404,0xd0bb8806,0x8c03,0x1c613,0x1aca14,0xafb44e16,0x8a48c25,0x14c8d9026,0x79d5235,0x137835636,0x31443,0xeacd845,0x2da53,0xd951e55,0x936064,0x8b2674,0x59e83,0x3e883,0x55c93,0x3ae93]⟩
  orientation := row23634Orientation
  cuts := row23634Cuts
  tree := tree23634
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
