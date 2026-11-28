module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box15

/-! # Ordered-face row 22839

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22839 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box22839_0) (box22839_1)) (.split (204896190859312) (box22839_2) (box22839_3))) (.split (206004498580110) (.split (205635062673177) (box22839_4) (box22839_5)) (.split (206373934487043) (box22839_6) (box22839_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22839_8) (box22839_9)) (.split (207851678114774) (box22839_10) (box22839_11))) (.split (208959985835573) (.split (208590549928640) (box22839_12) (box22839_13)) (.split (209329421742506) (box22839_14) (box22839_15))))

theorem tree22839_checked : tree22839.withAngles row22839Pattern row22839Orientation.signs row22839Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22839_0_checked box22839_1_checked) (CoherenceTree.withAngles_split_of box22839_2_checked box22839_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22839_4_checked box22839_5_checked) (CoherenceTree.withAngles_split_of box22839_6_checked box22839_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22839_8_checked box22839_9_checked) (CoherenceTree.withAngles_split_of box22839_10_checked box22839_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22839_12_checked box22839_13_checked) (CoherenceTree.withAngles_split_of box22839_14_checked box22839_15_checked))))

def case22839 : FaceCase 12 Order12.bounds tab12 where
  index := 22839
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJ,cEi,dhK,dGe,eIl,fkg",12,0x405000804002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0xe4cd845,0x5dda54,0xd921e55,0x24dbd6066,0x234b32676,0xa45e84,0x742a94]⟩
  orientation := row22839Orientation
  cuts := row22839Cuts
  tree := tree22839
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22839_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
