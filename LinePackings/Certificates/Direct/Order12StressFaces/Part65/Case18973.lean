module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Box07

/-! # Ordered-face row 18973

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18973 : CoherenceTree 12 := .split (206743370393976) (box18973_0) (.split (208221114021707) (.split (207482242207841) (box18973_1) (.split (207851678114774) (box18973_2) (box18973_3))) (.split (208959985835573) (.split (208590549928640) (box18973_4) (box18973_5)) (.split (209329421742506) (box18973_6) (box18973_7))))

theorem tree18973_checked : tree18973.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of box18973_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18973_1_checked (CoherenceTree.withAngles_split_of box18973_2_checked box18973_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18973_4_checked box18973_5_checked) (CoherenceTree.withAngles_split_of box18973_6_checked box18973_7_checked))))

def case18973 : FaceCase 12 Order12.bounds tab12 where
  index := 18973
  code := ⟨"12 bcd,adef,afg,ahib,bij,bklc,cIJ,dJKL,dLGe,eGHk,fjH,fHI",12,0xa100121000a100214001000401404145,[0x228404,0xce9b0806,0x8c03,0x1c613,0x1aca14,0xad93ce16,0x440c24,0xaa49025,0x3c5234,0x99d5635,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x8b2694,0xb3e8a4,0xabaeb4,0x566e3,0x4a8f3]⟩
  orientation := row18973Orientation
  cuts := row18973Cuts
  tree := tree18973
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18973_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
