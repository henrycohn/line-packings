module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Box11

/-! # Ordered-face row 22836

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22836 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22836_0) (.split (206004498580110) (box22836_1) (.split (206373934487043) (box22836_2) (box22836_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box22836_4) (box22836_5)) (.split (207851678114774) (box22836_6) (box22836_7))) (.split (208959985835573) (.split (208590549928640) (box22836_8) (box22836_9)) (.split (209329421742506) (box22836_10) (box22836_11))))

theorem tree22836_checked : tree22836.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22836_0_checked (CoherenceTree.withAngles_split_of box22836_1_checked (CoherenceTree.withAngles_split_of box22836_2_checked box22836_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22836_4_checked box22836_5_checked) (CoherenceTree.withAngles_split_of box22836_6_checked box22836_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22836_8_checked box22836_9_checked) (CoherenceTree.withAngles_split_of box22836_10_checked box22836_11_checked))))

def case22836 : FaceCase 12 Order12.bounds tab12 where
  index := 22836
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJ,cEK,dKL,dGe,eHIl,fkIg",12,0x485000a04002140004008400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0xe4cd845,0x5dda54,0xd921e55,0x126de065,0x11b32675,0x51e83,0x3aa93,0x5eb03,0x52d13]⟩
  orientation := row22836Orientation
  cuts := row22836Cuts
  tree := tree22836
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22836_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
