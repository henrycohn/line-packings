module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18975Box10

/-! # Ordered-face row 18975

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18975 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box18975_0) (.split (206004498580110) (box18975_1) (box18975_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18975_3) (box18975_4)) (.split (207851678114774) (box18975_5) (box18975_6))) (.split (208959985835573) (.split (208590549928640) (box18975_7) (box18975_8)) (.split (209329421742506) (box18975_9) (box18975_10))))

theorem tree18975_checked : tree18975.withAngles row18975Pattern row18975Orientation.signs row18975Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18975_0_checked (CoherenceTree.withAngles_split_of box18975_1_checked box18975_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18975_3_checked box18975_4_checked) (CoherenceTree.withAngles_split_of box18975_5_checked box18975_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18975_7_checked box18975_8_checked) (CoherenceTree.withAngles_split_of box18975_9_checked box18975_10_checked))))

def case18975 : FaceCase 12 Order12.bounds tab12 where
  index := 18975
  code := ⟨"12 bcd,adef,afg,ahib,bij,bklc,cIJ,dJL,dLGe,eGHk,fjl,fkHI",12,0x4a100101000a100214001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0xaa49025,0x3c5234,0x99d5635,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x8b2694,0x5a8a3,0x56eb3,0xbd66e4,0x952cf4]⟩
  orientation := row18975Orientation
  cuts := row18975Cuts
  tree := tree18975
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18975_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
