module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Box13

/-! # Ordered-face row 22827

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22827 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box22827_0) (box22827_1)) (.split (206004498580110) (.split (205635062673177) (box22827_2) (box22827_3)) (.split (206373934487043) (box22827_4) (box22827_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22827_6) (box22827_7)) (.split (207851678114774) (box22827_8) (box22827_9))) (.split (208959985835573) (.split (208590549928640) (box22827_10) (box22827_11)) (.split (209329421742506) (box22827_12) (box22827_13))))

theorem tree22827_checked : tree22827.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22827_0_checked box22827_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22827_2_checked box22827_3_checked) (CoherenceTree.withAngles_split_of box22827_4_checked box22827_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22827_6_checked box22827_7_checked) (CoherenceTree.withAngles_split_of box22827_8_checked box22827_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22827_10_checked box22827_11_checked) (CoherenceTree.withAngles_split_of box22827_12_checked box22827_13_checked))))

def case22827 : FaceCase 12 Order12.bounds tab12 where
  index := 22827
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clIJ,cEK,dKG,dGe,eHIl,fkg",12,0x405000a04002140204008400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0xe4cd845,0x5dda54,0xd921e55,0x936064,0x8b2674,0x51e83,0x3aa93,0x8d2cc4,0xbd60d4]⟩
  orientation := row22827Orientation
  cuts := row22827Cuts
  tree := tree22827
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22827_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
