module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15

/-! # Ordered-face row 21995

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21995 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box21995_0) (box21995_1)) (.split (204896190859312) (box21995_2) (box21995_3))) (.split (206004498580110) (.split (205635062673177) (box21995_4) (box21995_5)) (.split (206373934487043) (box21995_6) (box21995_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21995_8) (box21995_9)) (.split (207851678114774) (box21995_10) (box21995_11))) (.split (208959985835573) (.split (208590549928640) (box21995_12) (box21995_13)) (.split (209329421742506) (box21995_14) (box21995_15))))

theorem tree21995_checked : tree21995.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21995_0_checked box21995_1_checked) (CoherenceTree.withAngles_split_of box21995_2_checked box21995_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21995_4_checked box21995_5_checked) (CoherenceTree.withAngles_split_of box21995_6_checked box21995_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21995_8_checked box21995_9_checked) (CoherenceTree.withAngles_split_of box21995_10_checked box21995_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21995_12_checked box21995_13_checked) (CoherenceTree.withAngles_split_of box21995_14_checked box21995_15_checked))))

def case21995 : FaceCase 12 Order12.bounds tab12 where
  index := 21995
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJE,cKi,dhL,dLG,eHl,fkIJ",12,0x681000204002040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0xeaa5845,0xbbc9a55,0xd451e55,0x95e064,0x8da674,0x85eae4,0xa5a2f4]⟩
  orientation := row21995Orientation
  cuts := row21995Cuts
  tree := tree21995
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
