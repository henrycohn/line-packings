module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15

/-! # Ordered-face row 29424

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29424 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box29424_0) (box29424_1)) (.split (204896190859312) (box29424_2) (box29424_3))) (.split (206004498580110) (.split (205635062673177) (box29424_4) (box29424_5)) (.split (206373934487043) (box29424_6) (box29424_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29424_8) (box29424_9)) (.split (207851678114774) (box29424_10) (box29424_11))) (.split (208959985835573) (.split (208590549928640) (box29424_12) (box29424_13)) (.split (209329421742506) (box29424_14) (box29424_15))))

theorem tree29424_checked : tree29424.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29424_0_checked box29424_1_checked) (CoherenceTree.withAngles_split_of box29424_2_checked box29424_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29424_4_checked box29424_5_checked) (CoherenceTree.withAngles_split_of box29424_6_checked box29424_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29424_8_checked box29424_9_checked) (CoherenceTree.withAngles_split_of box29424_10_checked box29424_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29424_12_checked box29424_13_checked) (CoherenceTree.withAngles_split_of box29424_14_checked box29424_15_checked))))

def case29424 : FaceCase 12 Order12.bounds tab12 where
  index := 29424
  code := ⟨"12 bcd,adef,aghi,ajeb,bdGH,bkl,clE,cEK,cKj,diL,fHI,fJg",12,0x205000a10010040001008408400444145,[0x8cb28406,0x6940805,0x8c03,0x1c613,0x6bbb4a16,0x58cce15,0x20c23,0xaa3d025,0x1d233,0x9755635,0x725844,0x855c44,0x6a1e54,0x7d2254,0x86de465,0x13b31275,0x169c68a5,0x1584aeb5]⟩
  orientation := row29424Orientation
  cuts := row29424Cuts
  tree := tree29424
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29424_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
