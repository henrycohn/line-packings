module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Box15

/-! # Ordered-face row 12157

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12157 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12157_0) (box12157_1)) (.split (204896190859312) (box12157_2) (box12157_3))) (.split (206004498580110) (.split (205635062673177) (box12157_4) (box12157_5)) (.split (206373934487043) (box12157_6) (box12157_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12157_8) (box12157_9)) (.split (207851678114774) (box12157_10) (box12157_11))) (.split (208959985835573) (.split (208590549928640) (box12157_12) (box12157_13)) (.split (209329421742506) (box12157_14) (box12157_15))))

theorem tree12157_checked : tree12157.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12157_0_checked box12157_1_checked) (CoherenceTree.withAngles_split_of box12157_2_checked box12157_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12157_4_checked box12157_5_checked) (CoherenceTree.withAngles_split_of box12157_6_checked box12157_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12157_8_checked box12157_9_checked) (CoherenceTree.withAngles_split_of box12157_10_checked box12157_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12157_12_checked box12157_13_checked) (CoherenceTree.withAngles_split_of box12157_14_checked box12157_15_checked))))

def case12157 : FaceCase 12 Order12.bounds tab12 where
  index := 12157
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckIg,cfJh,dgl,dlFj,eiG,eLf,hKi",12,0x850000014012100084041010401004145,[0x8aa20406,0x6730805,0x8c03,0x1c613,0x69aaca16,0x56bce15,0x8940c25,0x78cd235,0x31443,0x2da53,0x859c64,0x7de274,0x2977b6486,0x26c75aa96,0x64e2a4,0x8de8a4,0x849ab4,0xada0b4]⟩
  orientation := row12157Orientation
  cuts := row12157Cuts
  tree := tree12157
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
