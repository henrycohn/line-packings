module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Box12

/-! # Ordered-face row 22705

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22705 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22705_0) (.split (206004498580110) (.split (205635062673177) (box22705_1) (box22705_2)) (.split (206373934487043) (box22705_3) (box22705_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22705_5) (box22705_6)) (.split (207851678114774) (box22705_7) (box22705_8))) (.split (208959985835573) (.split (208590549928640) (box22705_9) (box22705_10)) (.split (209329421742506) (box22705_11) (box22705_12))))

theorem tree22705_checked : tree22705.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22705_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22705_1_checked box22705_2_checked) (CoherenceTree.withAngles_split_of box22705_3_checked box22705_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22705_5_checked box22705_6_checked) (CoherenceTree.withAngles_split_of box22705_7_checked box22705_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22705_9_checked box22705_10_checked) (CoherenceTree.withAngles_split_of box22705_11_checked box22705_12_checked))))

def case22705 : FaceCase 12 Order12.bounds tab12 where
  index := 22705
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,bkc,clJ,cEi,dhKL,dGe,eIlf,gkI",12,0x484000814002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xcb51445,0xe4cd845,0xbadda55,0xd921e55,0x126de065,0x11b32675,0xa45e84,0x742a94,0x5eb03,0x52d13]⟩
  orientation := row22705Orientation
  cuts := row22705Cuts
  tree := tree22705
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22705_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
