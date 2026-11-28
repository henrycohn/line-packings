module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Box10

/-! # Ordered-face row 27956

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27956 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27956_0) (.split (206004498580110) (box27956_1) (box27956_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27956_3) (box27956_4)) (.split (207851678114774) (box27956_5) (box27956_6))) (.split (208959985835573) (.split (208590549928640) (box27956_7) (box27956_8)) (.split (209329421742506) (box27956_9) (box27956_10))))

theorem tree27956_checked : tree27956.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27956_0_checked (CoherenceTree.withAngles_split_of box27956_1_checked box27956_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27956_3_checked box27956_4_checked) (CoherenceTree.withAngles_split_of box27956_5_checked box27956_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27956_7_checked box27956_8_checked) (CoherenceTree.withAngles_split_of box27956_9_checked box27956_10_checked))))

def case27956 : FaceCase 12 Order12.bounds tab12 where
  index := 27956
  code := ⟨"12 bcd,adef,agh,aijb,bkHf,beHl,clK,cEFi,dhL,dLk,ejG,fIJg",12,0x285001084000040404028400410404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0xe4d5845,0xda21e55,0x95e064,0x8da674,0x29e83,0x39693,0xb45ea4,0x742eb4,0xacecc4,0xbca8d4]⟩
  orientation := row27956Orientation
  cuts := row27956Cuts
  tree := tree27956
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27956_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
