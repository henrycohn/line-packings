module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15

/-! # Ordered-face row 29675

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29675 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box29675_0) (box29675_1)) (.split (204896190859312) (box29675_2) (box29675_3))) (.split (206004498580110) (.split (205635062673177) (box29675_4) (box29675_5)) (.split (206373934487043) (box29675_6) (box29675_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29675_8) (box29675_9)) (.split (207851678114774) (box29675_10) (box29675_11))) (.split (208959985835573) (.split (208590549928640) (box29675_12) (box29675_13)) (.split (209329421742506) (box29675_14) (box29675_15))))

theorem tree29675_checked : tree29675.withAngles row29675Pattern row29675Orientation.signs row29675Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29675_0_checked box29675_1_checked) (CoherenceTree.withAngles_split_of box29675_2_checked box29675_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29675_4_checked box29675_5_checked) (CoherenceTree.withAngles_split_of box29675_6_checked box29675_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29675_8_checked box29675_9_checked) (CoherenceTree.withAngles_split_of box29675_10_checked box29675_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29675_12_checked box29675_13_checked) (CoherenceTree.withAngles_split_of box29675_14_checked box29675_15_checked))))

def case29675 : FaceCase 12 Order12.bounds tab12 where
  index := 29675
  code := ⟨"12 bcd,adef,aghi,ajkb,bHI,bIl,clK,cKE,cEFj,diL,dGH,fJg",12,0x2050002810100400a1008400400404145,[0x8cb28406,0x6940805,0x8c03,0x1c613,0x6bbb4a16,0x58cce15,0x87d0c25,0x545024,0x7ab9235,0x4c1634,0x755844,0x825c44,0x6d1e54,0x7a2254,0x146de465,0x13b32a75,0xb4e2a4,0x84aeb4]⟩
  orientation := row29675Orientation
  cuts := row29675Cuts
  tree := tree29675
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29675_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
