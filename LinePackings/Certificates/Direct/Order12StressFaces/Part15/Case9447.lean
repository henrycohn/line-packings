module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box11

/-! # Ordered-face row 9447

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9447 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box9447_0) (box9447_1)) (.split (206004498580110) (box9447_2) (box9447_3))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box9447_4) (box9447_5)) (.split (207851678114774) (box9447_6) (box9447_7))) (.split (208959985835573) (.split (208590549928640) (box9447_8) (box9447_9)) (.split (209329421742506) (box9447_10) (box9447_11))))

theorem tree9447_checked : tree9447.withAngles row9447Pattern row9447Orientation.signs row9447Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9447_0_checked box9447_1_checked) (CoherenceTree.withAngles_split_of box9447_2_checked box9447_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9447_4_checked box9447_5_checked) (CoherenceTree.withAngles_split_of box9447_6_checked box9447_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9447_8_checked box9447_9_checked) (CoherenceTree.withAngles_split_of box9447_10_checked box9447_11_checked))))

def case9447 : FaceCase 12 Order12.bounds tab12 where
  index := 9447
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,cIEl,dlK,dKGe,eLf,fHI,gJh",12,0x214000a10000500214001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x95da84,0x36083,0x45893,0x65a694,0x147de4a5,0x13b3aab5]⟩
  orientation := row9447Orientation
  cuts := row9447Cuts
  tree := tree9447
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9447_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
