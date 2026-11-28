module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Box09

/-! # Ordered-face row 22837

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22837 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22837_0) (.split (206004498580110) (box22837_1) (box22837_2))) (.split (208221114021707) (.split (207482242207841) (box22837_3) (.split (207851678114774) (box22837_4) (box22837_5))) (.split (208959985835573) (.split (208590549928640) (box22837_6) (box22837_7)) (.split (209329421742506) (box22837_8) (box22837_9))))

theorem tree22837_checked : tree22837.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22837_0_checked (CoherenceTree.withAngles_split_of box22837_1_checked box22837_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22837_3_checked (CoherenceTree.withAngles_split_of box22837_4_checked box22837_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22837_6_checked box22837_7_checked) (CoherenceTree.withAngles_split_of box22837_8_checked box22837_9_checked))))

def case22837 : FaceCase 12 Order12.bounds tab12 where
  index := 22837
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJ,cEKi,dhK,dGe,eHIl,fkg",12,0x405000a04002140404008400401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x448c24,0xab51025,0x3cd234,0x9add635,0x659444,0xe4cd845,0x5dda54,0xd921e55,0x24dbd6066,0x234b32676,0x51e83,0x3aa93,0x42ae3,0x522f3]⟩
  orientation := row22837Orientation
  cuts := row22837Cuts
  tree := tree22837
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22837_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
