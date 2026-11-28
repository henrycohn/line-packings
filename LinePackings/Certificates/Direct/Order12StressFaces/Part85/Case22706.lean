module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box15

/-! # Ordered-face row 22706

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22706 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box22706_0) (box22706_1)) (.split (204896190859312) (box22706_2) (box22706_3))) (.split (206004498580110) (.split (205635062673177) (box22706_4) (box22706_5)) (.split (206373934487043) (box22706_6) (box22706_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22706_8) (box22706_9)) (.split (207851678114774) (box22706_10) (box22706_11))) (.split (208959985835573) (.split (208590549928640) (box22706_12) (box22706_13)) (.split (209329421742506) (box22706_14) (box22706_15))))

theorem tree22706_checked : tree22706.withAngles row22706Pattern row22706Orientation.signs row22706Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22706_0_checked box22706_1_checked) (CoherenceTree.withAngles_split_of box22706_2_checked box22706_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22706_4_checked box22706_5_checked) (CoherenceTree.withAngles_split_of box22706_6_checked box22706_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22706_8_checked box22706_9_checked) (CoherenceTree.withAngles_split_of box22706_10_checked box22706_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22706_12_checked box22706_13_checked) (CoherenceTree.withAngles_split_of box22706_14_checked box22706_15_checked))))

def case22706 : FaceCase 12 Order12.bounds tab12 where
  index := 22706
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,bkc,clJ,cEi,dhL,dGe,elf,gkI",12,0x484000014002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xcb51445,0xe4cd845,0xbadda55,0xd921e55,0x126de065,0x11b32675,0x14b45e85,0xe85ea95]⟩
  orientation := row22706Orientation
  cuts := row22706Cuts
  tree := tree22706
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
