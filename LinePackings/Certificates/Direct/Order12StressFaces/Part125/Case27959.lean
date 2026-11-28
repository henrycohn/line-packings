module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Box10

/-! # Ordered-face row 27959

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27959 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27959_0) (.split (206004498580110) (box27959_1) (box27959_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27959_3) (box27959_4)) (.split (207851678114774) (box27959_5) (box27959_6))) (.split (208959985835573) (.split (208590549928640) (box27959_7) (box27959_8)) (.split (209329421742506) (box27959_9) (box27959_10))))

theorem tree27959_checked : tree27959.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27959_0_checked (CoherenceTree.withAngles_split_of box27959_1_checked box27959_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27959_3_checked box27959_4_checked) (CoherenceTree.withAngles_split_of box27959_5_checked box27959_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27959_7_checked box27959_8_checked) (CoherenceTree.withAngles_split_of box27959_9_checked box27959_10_checked))))

def case27959 : FaceCase 12 Order12.bounds tab12 where
  index := 27959
  code := ⟨"12 bcd,adef,agh,aijb,bkHf,beHl,clK,cEFi,dhj,diLk,ejG,fJg",12,0x205001084010040404028400410404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0xe4d5845,0xda21e55,0x4a063,0x46673,0x29e83,0x39693,0x169c5ea5,0xe84aeb5,0xacecc4,0xbca8d4]⟩
  orientation := row27959Orientation
  cuts := row27959Cuts
  tree := tree27959
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27959_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
