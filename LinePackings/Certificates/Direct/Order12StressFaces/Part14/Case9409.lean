module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Box15

/-! # Ordered-face row 9409

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9409 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box9409_0) (box9409_1)) (.split (204896190859312) (box9409_2) (box9409_3))) (.split (206004498580110) (.split (205635062673177) (box9409_4) (box9409_5)) (.split (206373934487043) (box9409_6) (box9409_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box9409_8) (box9409_9)) (.split (207851678114774) (box9409_10) (box9409_11))) (.split (208959985835573) (.split (208590549928640) (box9409_12) (box9409_13)) (.split (209329421742506) (box9409_14) (box9409_15))))

theorem tree9409_checked : tree9409.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9409_0_checked box9409_1_checked) (CoherenceTree.withAngles_split_of box9409_2_checked box9409_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9409_4_checked box9409_5_checked) (CoherenceTree.withAngles_split_of box9409_6_checked box9409_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9409_8_checked box9409_9_checked) (CoherenceTree.withAngles_split_of box9409_10_checked box9409_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9409_12_checked box9409_13_checked) (CoherenceTree.withAngles_split_of box9409_14_checked box9409_15_checked))))

def case9409 : FaceCase 12 Order12.bounds tab12 where
  index := 9409
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjHk,ckEl,dlF,dKe,eLf,fIg,gJh",12,0x214000850000500014021008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0x651444,0x5d5a54,0x10aadc65,0xf552275,0x95da84,0x6d6084,0x8d1894,0x65a694,0x7de4a4,0x9d9cb4]⟩
  orientation := row9409Orientation
  cuts := row9409Cuts
  tree := tree9409
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
