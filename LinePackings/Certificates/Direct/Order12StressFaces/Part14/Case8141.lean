module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15

/-! # Ordered-face row 8141

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree8141 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box8141_0) (box8141_1)) (.split (204896190859312) (box8141_2) (box8141_3))) (.split (206004498580110) (.split (205635062673177) (box8141_4) (box8141_5)) (.split (206373934487043) (box8141_6) (box8141_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box8141_8) (box8141_9)) (.split (207851678114774) (box8141_10) (box8141_11))) (.split (208959985835573) (.split (208590549928640) (box8141_12) (box8141_13)) (.split (209329421742506) (box8141_14) (box8141_15))))

theorem tree8141_checked : tree8141.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8141_0_checked box8141_1_checked) (CoherenceTree.withAngles_split_of box8141_2_checked box8141_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8141_4_checked box8141_5_checked) (CoherenceTree.withAngles_split_of box8141_6_checked box8141_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8141_8_checked box8141_9_checked) (CoherenceTree.withAngles_split_of box8141_10_checked box8141_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8141_12_checked box8141_13_checked) (CoherenceTree.withAngles_split_of box8141_14_checked box8141_15_checked))))

def case8141 : FaceCase 12 Order12.bounds tab12 where
  index := 8141
  code := ⟨"12 bcd,ade,afg,ahb,biGj,cjk,cIEl,dlJK,eKG,eLHf,fHI,gJh",12,0x214000a10008500210001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x110ab8c26,0xefa45236,0xc8d1445,0xbac1a55,0x95da84,0x36083,0x45893,0x65a694,0xa3e4a4,0x9baab4,0x4ece3,0x5e4f3]⟩
  orientation := row8141Orientation
  cuts := row8141Cuts
  tree := tree8141
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree8141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
