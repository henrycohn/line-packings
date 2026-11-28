module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Box07

/-! # Ordered-face row 18972

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18972 : CoherenceTree 12 := .split (206743370393976) (box18972_0) (.split (208221114021707) (.split (207482242207841) (box18972_1) (.split (207851678114774) (box18972_2) (box18972_3))) (.split (208959985835573) (.split (208590549928640) (box18972_4) (box18972_5)) (.split (209329421742506) (box18972_6) (box18972_7))))

theorem tree18972_checked : tree18972.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box18972_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18972_1_checked (CoherenceTree.withAngles_split_of box18972_2_checked box18972_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18972_4_checked box18972_5_checked) (CoherenceTree.withAngles_split_of box18972_6_checked box18972_7_checked))))

def case18972 : FaceCase 12 Order12.bounds tab12 where
  index := 18972
  code := ⟨"12 bcd,adef,afg,ahib,bij,bklc,cIJ,dJK,dLGe,eGHk,fjHl,fkI",12,0x48100121000a100214001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0xaa49025,0x3c5234,0x99d5635,0xc8d9445,0xbbc1a55,0x10bd5c65,0xfa5a275,0x936084,0x8b2694,0x5a8a3,0x56eb3,0x566e3,0x4a8f3]⟩
  orientation := row18972Orientation
  cuts := row18972Cuts
  tree := tree18972
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18972_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
