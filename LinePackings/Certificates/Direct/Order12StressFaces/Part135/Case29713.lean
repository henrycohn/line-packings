module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15

/-! # Ordered-face row 29713

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29713 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box29713_0) (box29713_1)) (.split (204896190859312) (box29713_2) (box29713_3))) (.split (206004498580110) (.split (205635062673177) (box29713_4) (box29713_5)) (.split (206373934487043) (box29713_6) (box29713_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29713_8) (box29713_9)) (.split (207851678114774) (box29713_10) (box29713_11))) (.split (208959985835573) (.split (208590549928640) (box29713_12) (box29713_13)) (.split (209329421742506) (box29713_14) (box29713_15))))

theorem tree29713_checked : tree29713.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29713_0_checked box29713_1_checked) (CoherenceTree.withAngles_split_of box29713_2_checked box29713_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29713_4_checked box29713_5_checked) (CoherenceTree.withAngles_split_of box29713_6_checked box29713_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29713_8_checked box29713_9_checked) (CoherenceTree.withAngles_split_of box29713_10_checked box29713_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29713_12_checked box29713_13_checked) (CoherenceTree.withAngles_split_of box29713_14_checked box29713_15_checked))))

def case29713 : FaceCase 12 Order12.bounds tab12 where
  index := 29713
  code := ⟨"12 bcd,adef,aghi,ajkb,bHIf,belg,cfK,cKE,cEj,diL,dLGH,fJK",12,0xa01000281010040021008410410404145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x87d0c25,0x29023,0x7ab9235,0x25633,0x755844,0x825c44,0x6d1e54,0x7a2254,0xa5e464,0x9daa74,0xab4e285,0x1095d695,0x656ca4,0xbd1ab4]⟩
  orientation := row29713Orientation
  cuts := row29713Cuts
  tree := tree29713
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29713_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
