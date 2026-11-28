module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Box09

/-! # Ordered-face row 27958

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27958 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27958_0) (.split (206004498580110) (box27958_1) (box27958_2))) (.split (208221114021707) (.split (207482242207841) (box27958_3) (.split (207851678114774) (box27958_4) (box27958_5))) (.split (208959985835573) (.split (208590549928640) (box27958_6) (box27958_7)) (.split (209329421742506) (box27958_8) (box27958_9))))

theorem tree27958_checked : tree27958.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27958_0_checked (CoherenceTree.withAngles_split_of box27958_1_checked box27958_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27958_3_checked (CoherenceTree.withAngles_split_of box27958_4_checked box27958_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27958_6_checked box27958_7_checked) (CoherenceTree.withAngles_split_of box27958_8_checked box27958_9_checked))))

def case27958 : FaceCase 12 Order12.bounds tab12 where
  index := 27958
  code := ⟨"12 bcd,adef,agh,aijb,bkHf,beHl,clK,cEFi,dhLj,dik,ejG,fIg",12,0x85001084010040404028400410404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0xe4d5845,0xda21e55,0x4a063,0x46673,0x29e83,0x39693,0xb45ea4,0x742eb4,0x159c6cc5,0x1784a8d5]⟩
  orientation := row27958Orientation
  cuts := row27958Cuts
  tree := tree27958
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27958_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
