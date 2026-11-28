module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Box13

/-! # Ordered-face row 29689

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29689 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box29689_0) (box29689_1)) (.split (206004498580110) (.split (205635062673177) (box29689_2) (box29689_3)) (.split (206373934487043) (box29689_4) (box29689_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29689_6) (box29689_7)) (.split (207851678114774) (box29689_8) (box29689_9))) (.split (208959985835573) (.split (208590549928640) (box29689_10) (box29689_11)) (.split (209329421742506) (box29689_12) (box29689_13))))

theorem tree29689_checked : tree29689.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29689_0_checked box29689_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29689_2_checked box29689_3_checked) (CoherenceTree.withAngles_split_of box29689_4_checked box29689_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29689_6_checked box29689_7_checked) (CoherenceTree.withAngles_split_of box29689_8_checked box29689_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29689_10_checked box29689_11_checked) (CoherenceTree.withAngles_split_of box29689_12_checked box29689_13_checked))))

def case29689 : FaceCase 12 Order12.bounds tab12 where
  index := 29689
  code := ⟨"12 bcd,adef,aghi,ajkb,bHI,blg,cfKh,cgKE,cEj,diL,dLGH,fJK",12,0xa01000281010040021048410400404145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x87d0c25,0x1569c5026,0x7ab9235,0x13095d636,0x39843,0x825c44,0x35e53,0x7a2254,0xa5e464,0x9daa74,0x656ca4,0xbd1ab4,0x3aac3,0x51ed3]⟩
  orientation := row29689Orientation
  cuts := row29689Cuts
  tree := tree29689
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29689_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
