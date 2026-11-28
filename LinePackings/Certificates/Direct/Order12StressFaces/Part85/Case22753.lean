module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Box08

/-! # Ordered-face row 22753

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22753 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22753_0) (box22753_1)) (.split (208221114021707) (.split (207482242207841) (box22753_2) (.split (207851678114774) (box22753_3) (box22753_4))) (.split (208959985835573) (.split (208590549928640) (box22753_5) (box22753_6)) (.split (209329421742506) (box22753_7) (box22753_8))))

theorem tree22753_checked : tree22753.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22753_0_checked box22753_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22753_2_checked (CoherenceTree.withAngles_split_of box22753_3_checked box22753_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22753_5_checked box22753_6_checked) (CoherenceTree.withAngles_split_of box22753_7_checked box22753_8_checked))))

def case22753 : FaceCase 12 Order12.bounds tab12 where
  index := 22753
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,bkgc,cflJ,cEi,dhL,dGe,elf,gkI",12,0x484000014002140404008410401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0x31443,0xe4cd845,0x2da53,0xd921e55,0x126de065,0x11b32675,0x14b45e85,0xe85ea95,0x65a8a4,0xaddab4]⟩
  orientation := row22753Orientation
  cuts := row22753Cuts
  tree := tree22753
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22753_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
