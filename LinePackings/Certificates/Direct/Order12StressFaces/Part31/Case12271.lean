module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15

/-! # Ordered-face row 12271

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12271 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box12271_0) (box12271_1)) (.split (204896190859312) (box12271_2) (box12271_3))) (.split (206004498580110) (.split (205635062673177) (box12271_4) (box12271_5)) (.split (206373934487043) (box12271_6) (box12271_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12271_8) (box12271_9)) (.split (207851678114774) (box12271_10) (box12271_11))) (.split (208959985835573) (.split (208590549928640) (box12271_12) (box12271_13)) (.split (209329421742506) (box12271_14) (box12271_15))))

theorem tree12271_checked : tree12271.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12271_0_checked box12271_1_checked) (CoherenceTree.withAngles_split_of box12271_2_checked box12271_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12271_4_checked box12271_5_checked) (CoherenceTree.withAngles_split_of box12271_6_checked box12271_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12271_8_checked box12271_9_checked) (CoherenceTree.withAngles_split_of box12271_10_checked box12271_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12271_12_checked box12271_13_checked) (CoherenceTree.withAngles_split_of box12271_14_checked box12271_15_checked))))

def case12271 : FaceCase 12 Order12.bounds tab12 where
  index := 12271
  code := ⟨"12 bcd,ade,afg,ahib,bjk,clI,cJh,dgKL,dLFj,eiG,eHl,fkHI",12,0x4a1000204012100084041000401004145,[0x1156a20407,0x6730805,0x8c03,0x1c613,0xd35baca17,0x56bce15,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x85dc64,0x7da274,0x147b6485,0x1363aa95,0x46ca3,0x5e0b3,0x5eae3,0x52cf3]⟩
  orientation := row12271Orientation
  cuts := row12271Cuts
  tree := tree12271
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
