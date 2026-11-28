module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Box08

/-! # Ordered-face row 27645

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27645 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27645_0) (box27645_1)) (.split (208221114021707) (.split (207482242207841) (box27645_2) (.split (207851678114774) (box27645_3) (box27645_4))) (.split (208959985835573) (.split (208590549928640) (box27645_5) (box27645_6)) (.split (209329421742506) (box27645_7) (box27645_8))))

theorem tree27645_checked : tree27645.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27645_0_checked box27645_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27645_2_checked (CoherenceTree.withAngles_split_of box27645_3_checked box27645_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27645_5_checked box27645_6_checked) (CoherenceTree.withAngles_split_of box27645_7_checked box27645_8_checked))))

def case27645 : FaceCase 12 Order12.bounds tab12 where
  index := 27645
  code := ⟨"12 bcd,adef,agh,aijb,bjGk,bkl,clJE,cKi,dhLj,diGe,eHf,fIg",12,0x85000214012140404000408400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0xeaa5845,0xd451e55,0x4a063,0x46673,0x36483,0x4d893,0x168be8a5,0x15742eb5,0x9c6cc4,0xbc24d4]⟩
  orientation := row27645Orientation
  cuts := row27645Cuts
  tree := tree27645
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27645_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
