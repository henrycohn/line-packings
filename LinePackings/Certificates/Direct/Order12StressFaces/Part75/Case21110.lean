module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15

/-! # Ordered-face row 21110

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21110 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21110_0) (box21110_1)) (.split (204896190859312) (box21110_2) (box21110_3))) (.split (206004498580110) (.split (205635062673177) (box21110_4) (box21110_5)) (.split (206373934487043) (box21110_6) (box21110_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21110_8) (box21110_9)) (.split (207851678114774) (box21110_10) (box21110_11))) (.split (208959985835573) (.split (208590549928640) (box21110_12) (box21110_13)) (.split (209329421742506) (box21110_14) (box21110_15))))

theorem tree21110_checked : tree21110.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21110_0_checked box21110_1_checked) (CoherenceTree.withAngles_split_of box21110_2_checked box21110_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21110_4_checked box21110_5_checked) (CoherenceTree.withAngles_split_of box21110_6_checked box21110_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21110_8_checked box21110_9_checked) (CoherenceTree.withAngles_split_of box21110_10_checked box21110_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21110_12_checked box21110_13_checked) (CoherenceTree.withAngles_split_of box21110_14_checked box21110_15_checked))))

def case21110 : FaceCase 12 Order12.bounds tab12 where
  index := 21110
  code := ⟨"12 bcd,adef,afgh,aieb,bdGj,bkc,clE,cJi,dhL,eHk,fjl,gkI",12,0x484001010008100404000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xcb51445,0xe9a5845,0xbadda55,0xd449e55,0x86de065,0x11b31275,0x10bd66e5,0x12a5a2f5]⟩
  orientation := row21110Orientation
  cuts := row21110Cuts
  tree := tree21110
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
