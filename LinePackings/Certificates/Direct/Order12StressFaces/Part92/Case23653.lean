module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23653Box10

/-! # Ordered-face row 23653

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23653 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box23653_0) (.split (206004498580110) (box23653_1) (box23653_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23653_3) (box23653_4)) (.split (207851678114774) (box23653_5) (box23653_6))) (.split (208959985835573) (.split (208590549928640) (box23653_7) (box23653_8)) (.split (209329421742506) (box23653_9) (box23653_10))))

theorem tree23653_checked : tree23653.withAngles row23653Pattern row23653Orientation.signs row23653Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23653_0_checked (CoherenceTree.withAngles_split_of box23653_1_checked box23653_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23653_3_checked box23653_4_checked) (CoherenceTree.withAngles_split_of box23653_5_checked box23653_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23653_7_checked box23653_8_checked) (CoherenceTree.withAngles_split_of box23653_9_checked box23653_10_checked))))

def case23653 : FaceCase 12 Order12.bounds tab12 where
  index := 23653
  code := ⟨"12 bcd,adef,afgh,aijb,bkHl,blc,clJ,cKEi,dhL,dGk,ejH,eIgf",12,0x85401204002040404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x8a48c25,0x559024,0x79d5235,0x4dd634,0x659444,0xeacd845,0x5dda54,0xd951e55,0x126de065,0x11b32675,0xb45e84,0x3e883,0x55c93,0x742e94]⟩
  orientation := row23653Orientation
  cuts := row23653Cuts
  tree := tree23653
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23653_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
