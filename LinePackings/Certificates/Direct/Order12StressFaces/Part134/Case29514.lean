module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Box14

/-! # Ordered-face row 29514

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29514 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box29514_0) (.split (204896190859312) (box29514_1) (box29514_2))) (.split (206004498580110) (.split (205635062673177) (box29514_3) (box29514_4)) (.split (206373934487043) (box29514_5) (box29514_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29514_7) (box29514_8)) (.split (207851678114774) (box29514_9) (box29514_10))) (.split (208959985835573) (.split (208590549928640) (box29514_11) (box29514_12)) (.split (209329421742506) (box29514_13) (box29514_14))))

theorem tree29514_checked : tree29514.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29514_0_checked (CoherenceTree.withAngles_split_of box29514_1_checked box29514_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29514_3_checked box29514_4_checked) (CoherenceTree.withAngles_split_of box29514_5_checked box29514_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29514_7_checked box29514_8_checked) (CoherenceTree.withAngles_split_of box29514_9_checked box29514_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29514_11_checked box29514_12_checked) (CoherenceTree.withAngles_split_of box29514_13_checked box29514_14_checked))))

def case29514 : FaceCase 12 Order12.bounds tab12 where
  index := 29514
  code := ⟨"12 bcd,adef,aghi,ajeb,bdHk,bkg,cflh,cgE,cKj,diL,eIlf,gkJ",12,0x604000814010040001048410400444145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x20c23,0x551024,0x1d233,0x4d5634,0x39843,0x10aa5c45,0x35e53,0xf452255,0x10f6de466,0x276639276,0x65a8a4,0xaddab4,0x95eb04,0xa5a714]⟩
  orientation := row29514Orientation
  cuts := row29514Cuts
  tree := tree29514
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29514_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
