module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box12

/-! # Ordered-face row 21109

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21109 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21109_0) (.split (206004498580110) (.split (205635062673177) (box21109_1) (box21109_2)) (.split (206373934487043) (box21109_3) (box21109_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21109_5) (box21109_6)) (.split (207851678114774) (box21109_7) (box21109_8))) (.split (208959985835573) (.split (208590549928640) (box21109_9) (box21109_10)) (.split (209329421742506) (box21109_11) (box21109_12))))

theorem tree21109_checked : tree21109.withAngles row21109Pattern row21109Orientation.signs row21109Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21109_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21109_1_checked box21109_2_checked) (CoherenceTree.withAngles_split_of box21109_3_checked box21109_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21109_5_checked box21109_6_checked) (CoherenceTree.withAngles_split_of box21109_7_checked box21109_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21109_9_checked box21109_10_checked) (CoherenceTree.withAngles_split_of box21109_11_checked box21109_12_checked))))

def case21109 : FaceCase 12 Order12.bounds tab12 where
  index := 21109
  code := ⟨"12 bcd,adef,afgh,aieb,bdGj,bkc,clE,cJi,dhKL,eHk,fjIl,gkI",12,0x484001810008100404000408401444145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x20c23,0xaa49025,0x1d233,0x99d5635,0xcb51445,0xe9a5845,0xbadda55,0xd449e55,0x86de065,0x11b31275,0x8566e4,0x9522f4,0x5eb03,0x52d13]⟩
  orientation := row21109Orientation
  cuts := row21109Cuts
  tree := tree21109
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
