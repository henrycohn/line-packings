module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15

/-! # Ordered-face row 30378

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30378 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30378_0) (box30378_1)) (.split (204896190859312) (box30378_2) (box30378_3))) (.split (206004498580110) (.split (205635062673177) (box30378_4) (box30378_5)) (.split (206373934487043) (box30378_6) (box30378_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30378_8) (box30378_9)) (.split (207851678114774) (box30378_10) (box30378_11))) (.split (208959985835573) (.split (208590549928640) (box30378_12) (box30378_13)) (.split (209329421742506) (box30378_14) (box30378_15))))

theorem tree30378_checked : tree30378.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30378_0_checked box30378_1_checked) (CoherenceTree.withAngles_split_of box30378_2_checked box30378_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30378_4_checked box30378_5_checked) (CoherenceTree.withAngles_split_of box30378_6_checked box30378_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30378_8_checked box30378_9_checked) (CoherenceTree.withAngles_split_of box30378_10_checked box30378_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30378_12_checked box30378_13_checked) (CoherenceTree.withAngles_split_of box30378_14_checked box30378_15_checked))))

def case30378 : FaceCase 12 Order12.bounds tab12 where
  index := 30378
  code := ⟨"12 bcd,aef,afg,ahij,bjk,bIlc,clh,dgK,dKFL,dLe,eHI,fIJg",12,0x285000a04000140084041000401404045,[0x228404,0x6730805,0x2448c05,0x79a4615,0x1aca14,0x56bce15,0xa8d1025,0x9ac1635,0x659444,0x5dda54,0x855c64,0x95e064,0x7d2274,0x8da674,0x28f6de486,0x27663aa96,0x5a2a3,0x42eb3]⟩
  orientation := row30378Orientation
  cuts := row30378Cuts
  tree := tree30378
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
