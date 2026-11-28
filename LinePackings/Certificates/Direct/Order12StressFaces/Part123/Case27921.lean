module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Box10

/-! # Ordered-face row 27921

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27921 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27921_0) (box27921_1)) (.split (206004498580110) (box27921_2) (box27921_3))) (.split (208221114021707) (.split (207482242207841) (box27921_4) (.split (207851678114774) (box27921_5) (box27921_6))) (.split (208959985835573) (.split (208590549928640) (box27921_7) (box27921_8)) (.split (209329421742506) (box27921_9) (box27921_10))))

theorem tree27921_checked : tree27921.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27921_0_checked box27921_1_checked) (CoherenceTree.withAngles_split_of box27921_2_checked box27921_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27921_4_checked (CoherenceTree.withAngles_split_of box27921_5_checked box27921_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27921_7_checked box27921_8_checked) (CoherenceTree.withAngles_split_of box27921_9_checked box27921_10_checked))))

def case27921 : FaceCase 12 Order12.bounds tab12 where
  index := 27921
  code := ⟨"12 bcd,adef,agh,aijb,bkH,bHl,clK,cEFi,dhLj,diLk,ejG,fIJg",12,0x285001084010040404028400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x53d024,0x79d5235,0x4b9634,0xe4d5845,0xda21e55,0x4a063,0x46673,0xb45ea4,0x742eb4,0xacecc4,0xbca8d4,0x4af03,0x5a713]⟩
  orientation := row27921Orientation
  cuts := row27921Cuts
  tree := tree27921
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
