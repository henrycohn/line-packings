module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15

/-! # Ordered-face row 26365

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26365 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26365_0) (box26365_1)) (.split (204896190859312) (box26365_2) (box26365_3))) (.split (206004498580110) (.split (205635062673177) (box26365_4) (box26365_5)) (.split (206373934487043) (box26365_6) (box26365_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26365_8) (box26365_9)) (.split (207851678114774) (box26365_10) (box26365_11))) (.split (208959985835573) (.split (208590549928640) (box26365_12) (box26365_13)) (.split (209329421742506) (box26365_14) (box26365_15))))

theorem tree26365_checked : tree26365.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26365_0_checked box26365_1_checked) (CoherenceTree.withAngles_split_of box26365_2_checked box26365_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26365_4_checked box26365_5_checked) (CoherenceTree.withAngles_split_of box26365_6_checked box26365_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26365_8_checked box26365_9_checked) (CoherenceTree.withAngles_split_of box26365_10_checked box26365_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26365_12_checked box26365_13_checked) (CoherenceTree.withAngles_split_of box26365_14_checked box26365_15_checked))))

def case26365 : FaceCase 12 Order12.bounds tab12 where
  index := 26365
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckIE,cJl,dlG,eHf,fLg,hKi",12,0x850000050008500204000408400444145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x436064,0x8b1274,0x14bbe4a5,0x1375aab5,0x8de8c4,0xada0d4]⟩
  orientation := row26365Orientation
  cuts := row26365Cuts
  tree := tree26365
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
