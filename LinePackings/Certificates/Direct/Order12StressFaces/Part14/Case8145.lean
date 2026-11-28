module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box15

/-! # Ordered-face row 8145

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree8145 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box8145_0) (box8145_1)) (.split (204896190859312) (box8145_2) (box8145_3))) (.split (206004498580110) (.split (205635062673177) (box8145_4) (box8145_5)) (.split (206373934487043) (box8145_6) (box8145_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box8145_8) (box8145_9)) (.split (207851678114774) (box8145_10) (box8145_11))) (.split (208959985835573) (.split (208590549928640) (box8145_12) (box8145_13)) (.split (209329421742506) (box8145_14) (box8145_15))))

theorem tree8145_checked : tree8145.withAngles row8145Pattern row8145Orientation.signs row8145Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8145_0_checked box8145_1_checked) (CoherenceTree.withAngles_split_of box8145_2_checked box8145_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8145_4_checked box8145_5_checked) (CoherenceTree.withAngles_split_of box8145_6_checked box8145_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8145_8_checked box8145_9_checked) (CoherenceTree.withAngles_split_of box8145_10_checked box8145_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box8145_12_checked box8145_13_checked) (CoherenceTree.withAngles_split_of box8145_14_checked box8145_15_checked))))

def case8145 : FaceCase 12 Order12.bounds tab12 where
  index := 8145
  code := ⟨"12 bcd,ade,afg,ahb,biGj,cjk,ckEl,dli,ehK,eLf,fIg,gJh",12,0x214000850000500410001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x8838c25,0x77c5235,0x651444,0x5d5a54,0x95da84,0x6d6084,0x8d1894,0x65a694,0x2917de4a6,0x276742ab6]⟩
  orientation := row8145Orientation
  cuts := row8145Cuts
  tree := tree8145
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree8145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
