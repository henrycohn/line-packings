module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Box08

/-! # Ordered-face row 30503

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30503 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30503_0) (box30503_1)) (.split (208221114021707) (.split (207482242207841) (box30503_2) (.split (207851678114774) (box30503_3) (box30503_4))) (.split (208959985835573) (.split (208590549928640) (box30503_5) (box30503_6)) (.split (209329421742506) (box30503_7) (box30503_8))))

theorem tree30503_checked : tree30503.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30503_0_checked box30503_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30503_2_checked (CoherenceTree.withAngles_split_of box30503_3_checked box30503_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30503_5_checked box30503_6_checked) (CoherenceTree.withAngles_split_of box30503_7_checked box30503_8_checked))))

def case30503 : FaceCase 12 Order12.bounds tab12 where
  index := 30503
  code := ⟨"12 bcd,aef,afgh,ahij,bjk,blgc,cfIJ,cKd,dLGj,diGe,eHl,fkI",12,0x481000204012140204001410401404045,[0x228404,0x338804,0x2448c05,0x79a4615,0x1aca14,0x2bce14,0xab51025,0x9add635,0x31443,0x1d54cd846,0x2da53,0x1b2451e56,0x10bd5c65,0x4a063,0xfa5a275,0x46673,0x646ca4,0xbc1ab4,0x4e2c3,0x424d3]⟩
  orientation := row30503Orientation
  cuts := row30503Cuts
  tree := tree30503
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30503_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
