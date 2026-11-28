module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Box12

/-! # Ordered-face row 27971

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27971 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27971_0) (box27971_1)) (.split (206004498580110) (box27971_2) (.split (206373934487043) (box27971_3) (box27971_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27971_5) (box27971_6)) (.split (207851678114774) (box27971_7) (box27971_8))) (.split (208959985835573) (.split (208590549928640) (box27971_9) (box27971_10)) (.split (209329421742506) (box27971_11) (box27971_12))))

theorem tree27971_checked : tree27971.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27971_0_checked box27971_1_checked) (CoherenceTree.withAngles_split_of box27971_2_checked (CoherenceTree.withAngles_split_of box27971_3_checked box27971_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27971_5_checked box27971_6_checked) (CoherenceTree.withAngles_split_of box27971_7_checked box27971_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27971_9_checked box27971_10_checked) (CoherenceTree.withAngles_split_of box27971_11_checked box27971_12_checked))))

def case27971 : FaceCase 12 Order12.bounds tab12 where
  index := 27971
  code := ⟨"12 bcd,adef,agh,aijb,bkHf,bel,clK,cEi,dhLj,diLk,ejG,fIJg",12,0x285001084010040404008400410404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0xe4d5845,0xda21e55,0x4a063,0x46673,0xab45e85,0xe85d695,0xacecc4,0xbca8d4,0x4af03,0x5a713]⟩
  orientation := row27971Orientation
  cuts := row27971Cuts
  tree := tree27971
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27971_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
