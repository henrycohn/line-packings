module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Box11

/-! # Ordered-face row 12138

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12138 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box12138_0) (.split (206004498580110) (box12138_1) (.split (206373934487043) (box12138_2) (box12138_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12138_4) (box12138_5)) (.split (207851678114774) (box12138_6) (box12138_7))) (.split (208959985835573) (.split (208590549928640) (box12138_8) (box12138_9)) (.split (209329421742506) (box12138_10) (box12138_11))))

theorem tree12138_checked : tree12138.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12138_0_checked (CoherenceTree.withAngles_split_of box12138_1_checked (CoherenceTree.withAngles_split_of box12138_2_checked box12138_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12138_4_checked box12138_5_checked) (CoherenceTree.withAngles_split_of box12138_6_checked box12138_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12138_8_checked box12138_9_checked) (CoherenceTree.withAngles_split_of box12138_10_checked box12138_11_checked))))

def case12138 : FaceCase 12 Order12.bounds tab12 where
  index := 12138
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,clh,dglK,dFj,eiL,eLHf,gJKh",12,0xa14000214010100084041000401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x1969c5446,0x17095da56,0x105d5c65,0xfa2a275,0xa5e484,0x9daa94,0x3acc3,0x5ded3,0x56ce3,0x5e8f3]⟩
  orientation := row12138Orientation
  cuts := row12138Cuts
  tree := tree12138
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
