module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Box10

/-! # Ordered-face row 13174

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree13174 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box13174_0) (.split (206004498580110) (box13174_1) (box13174_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box13174_3) (box13174_4)) (.split (207851678114774) (box13174_5) (box13174_6))) (.split (208959985835573) (.split (208590549928640) (box13174_7) (box13174_8)) (.split (209329421742506) (box13174_9) (box13174_10))))

theorem tree13174_checked : tree13174.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13174_0_checked (CoherenceTree.withAngles_split_of box13174_1_checked box13174_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13174_3_checked box13174_4_checked) (CoherenceTree.withAngles_split_of box13174_5_checked box13174_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box13174_7_checked box13174_8_checked) (CoherenceTree.withAngles_split_of box13174_9_checked box13174_10_checked))))

def case13174 : FaceCase 12 Order12.bounds tab12 where
  index := 13174
  code := ⟨"12 bcd,ade,afg,ahib,bjkl,clHI,cJK,dKFi,dhFj,eiG,eGHl,ekf",12,0x401400284012100484021000401004145,[0x8ab20406,0xceab0806,0x8c03,0x1c613,0x69baca16,0xada3ce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0xa36484,0x5a883,0x9b2a94,0x56e93,0x45ea3,0x7d2ca4,0xbd5cb4,0x3a0b3]⟩
  orientation := row13174Orientation
  cuts := row13174Cuts
  tree := tree13174
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree13174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
