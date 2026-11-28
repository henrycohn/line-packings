module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Box10

/-! # Ordered-face row 22773

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22773 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box22773_0) (.split (204896190859312) (box22773_1) (box22773_2))) (.split (206004498580110) (.split (205635062673177) (box22773_3) (box22773_4)) (.split (206373934487043) (box22773_5) (box22773_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22773_7) (box22773_8)) (box22773_9)) (box22773_10))

theorem tree22773_checked : tree22773.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22773_0_checked (CoherenceTree.withAngles_split_of box22773_1_checked box22773_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22773_3_checked box22773_4_checked) (CoherenceTree.withAngles_split_of box22773_5_checked box22773_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22773_7_checked box22773_8_checked) box22773_9_checked) box22773_10_checked))

def case22773 : FaceCase 12 Order12.bounds tab12 where
  index := 22773
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,bklc,clJ,cEi,dhKL,dGe,eIf,fIg",12,0x85000814002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0x659444,0xe4cd845,0x5dda54,0xd921e55,0x126de065,0x11b32675,0xa45e84,0x742a94,0xb468a4,0xac2eb4]⟩
  orientation := row22773Orientation
  cuts := row22773Cuts
  tree := tree22773
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22773_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
