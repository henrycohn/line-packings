module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15

/-! # Ordered-face row 21998

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21998 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21998_0) (box21998_1)) (.split (204896190859312) (box21998_2) (box21998_3))) (.split (206004498580110) (.split (205635062673177) (box21998_4) (box21998_5)) (.split (206373934487043) (box21998_6) (box21998_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21998_8) (box21998_9)) (.split (207851678114774) (box21998_10) (box21998_11))) (.split (208959985835573) (.split (208590549928640) (box21998_12) (box21998_13)) (.split (209329421742506) (box21998_14) (box21998_15))))

theorem tree21998_checked : tree21998.withAngles row21998Pattern row21998Orientation.signs row21998Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21998_0_checked box21998_1_checked) (CoherenceTree.withAngles_split_of box21998_2_checked box21998_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21998_4_checked box21998_5_checked) (CoherenceTree.withAngles_split_of box21998_6_checked box21998_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21998_8_checked box21998_9_checked) (CoherenceTree.withAngles_split_of box21998_10_checked box21998_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21998_12_checked box21998_13_checked) (CoherenceTree.withAngles_split_of box21998_14_checked box21998_15_checked))))

def case21998 : FaceCase 12 Order12.bounds tab12 where
  index := 21998
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJE,cKi,dhj,diLG,eHl,fkJ",12,0x601000204012040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0xeaa5845,0xbbc9a55,0xd451e55,0x4a063,0x46673,0x1095eae5,0x14b4e2f5]⟩
  orientation := row21998Orientation
  cuts := row21998Cuts
  tree := tree21998
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21998_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
