module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Box05

/-! # Ordered-face row 9478

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9478 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box9478_0) (.split (206004498580110) (box9478_1) (box9478_2))) (.split (208221114021707) (.split (207482242207841) (box9478_3) (box9478_4)) (box9478_5))

theorem tree9478_checked : tree9478.withAngles row9478Pattern row9478Orientation.signs row9478Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9478_0_checked (CoherenceTree.withAngles_split_of box9478_1_checked box9478_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9478_3_checked box9478_4_checked) box9478_5_checked))

def case9478 : FaceCase 12 Order12.bounds tab12 where
  index := 9478
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,clEh,dgJ,dLe,eHkf,fjl,gkI",12,0x484001010008500014041008401004145,[0x8a920406,0x6730805,0x8c03,0x1c613,0x699aca16,0x56bce15,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x217acdc66,0x1f2a5a276,0x93da84,0x6de084,0x8d9894,0x63a694,0x524a3,0x4eab3]⟩
  orientation := row9478Orientation
  cuts := row9478Cuts
  tree := tree9478
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
