module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9477Box07

/-! # Ordered-face row 9477

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9477 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box9477_0) (box9477_1)) (.split (208221114021707) (.split (207482242207841) (box9477_2) (box9477_3)) (.split (208959985835573) (.split (208590549928640) (box9477_4) (box9477_5)) (.split (209329421742506) (box9477_6) (box9477_7))))

theorem tree9477_checked : tree9477.withAngles row9477Pattern row9477Orientation.signs row9477Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9477_0_checked box9477_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9477_2_checked box9477_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9477_4_checked box9477_5_checked) (CoherenceTree.withAngles_split_of box9477_6_checked box9477_7_checked))))

def case9477 : FaceCase 12 Order12.bounds tab12 where
  index := 9477
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,clEh,dgJ,dKLe,eHf,fIl,gkI",12,0x484000810008500014041008401004145,[0x8a920406,0x6730805,0x8c03,0x1c613,0x699aca16,0x56bce15,0x440c24,0x3c5234,0xcb51445,0xbadda55,0x2155cdc66,0x1f2552276,0x93da84,0x6de084,0x8d9894,0x63a694,0x5eb03,0x52d13]⟩
  orientation := row9477Orientation
  cuts := row9477Cuts
  tree := tree9477
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
