module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15

/-! # Ordered-face row 29512

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree29512 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box29512_0) (box29512_1)) (.split (204896190859312) (box29512_2) (box29512_3))) (.split (206004498580110) (.split (205635062673177) (box29512_4) (box29512_5)) (.split (206373934487043) (box29512_6) (box29512_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box29512_8) (box29512_9)) (.split (207851678114774) (box29512_10) (box29512_11))) (.split (208959985835573) (.split (208590549928640) (box29512_12) (box29512_13)) (.split (209329421742506) (box29512_14) (box29512_15))))

theorem tree29512_checked : tree29512.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29512_0_checked box29512_1_checked) (CoherenceTree.withAngles_split_of box29512_2_checked box29512_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29512_4_checked box29512_5_checked) (CoherenceTree.withAngles_split_of box29512_6_checked box29512_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29512_8_checked box29512_9_checked) (CoherenceTree.withAngles_split_of box29512_10_checked box29512_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box29512_12_checked box29512_13_checked) (CoherenceTree.withAngles_split_of box29512_14_checked box29512_15_checked))))

def case29512 : FaceCase 12 Order12.bounds tab12 where
  index := 29512
  code := ⟨"12 bcd,adef,aghi,ajeb,bdHk,bkg,cfl,clE,cKj,diL,eIf,gJh",12,0x214000814010040001008410400444145,[0x4628405,0x6940805,0x8c03,0x1c613,0x35b4a15,0x58cce15,0x20c23,0x551024,0x1d233,0x4d5634,0x759844,0x10aa5c45,0x6dde54,0xf452255,0x87de465,0x13b39275,0x1969c68a6,0x2b095dab6]⟩
  orientation := row29512Orientation
  cuts := row29512Cuts
  tree := tree29512
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree29512_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
