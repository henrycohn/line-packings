module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15

/-! # Ordered-face row 26277

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26277 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26277_0) (box26277_1)) (.split (204896190859312) (box26277_2) (box26277_3))) (.split (206004498580110) (.split (205635062673177) (box26277_4) (box26277_5)) (.split (206373934487043) (box26277_6) (box26277_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26277_8) (box26277_9)) (.split (207851678114774) (box26277_10) (box26277_11))) (.split (208959985835573) (.split (208590549928640) (box26277_12) (box26277_13)) (.split (209329421742506) (box26277_14) (box26277_15))))

theorem tree26277_checked : tree26277.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26277_0_checked box26277_1_checked) (CoherenceTree.withAngles_split_of box26277_2_checked box26277_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26277_4_checked box26277_5_checked) (CoherenceTree.withAngles_split_of box26277_6_checked box26277_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26277_8_checked box26277_9_checked) (CoherenceTree.withAngles_split_of box26277_10_checked box26277_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26277_12_checked box26277_13_checked) (CoherenceTree.withAngles_split_of box26277_14_checked box26277_15_checked))))

def case26277 : FaceCase 12 Order12.bounds tab12 where
  index := 26277
  code := ⟨"12 bcd,adef,agh,aieb,bdGH,bHj,ckE,cEFl,dlK,fLk,gjI,hJi",12,0x250001840000400004028408400444145,[0x1194928407,0xd0b38806,0x8c03,0x1c613,0xd73ab4a17,0xafbc4e16,0x20c23,0x53d024,0x1d233,0x4b9634,0x725844,0x6a1e54,0x86d6065,0x11a31275,0x95dea4,0x75a6b4,0xaced04,0xbca914]⟩
  orientation := row26277Orientation
  cuts := row26277Cuts
  tree := tree26277
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
