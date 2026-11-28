module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14

/-! # Ordered-face row 21991

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21991 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box21991_0) (.split (204896190859312) (box21991_1) (box21991_2))) (.split (206004498580110) (.split (205635062673177) (box21991_3) (box21991_4)) (.split (206373934487043) (box21991_5) (box21991_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21991_7) (box21991_8)) (.split (207851678114774) (box21991_9) (box21991_10))) (.split (208959985835573) (.split (208590549928640) (box21991_11) (box21991_12)) (.split (209329421742506) (box21991_13) (box21991_14))))

theorem tree21991_checked : tree21991.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21991_0_checked (CoherenceTree.withAngles_split_of box21991_1_checked box21991_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21991_3_checked box21991_4_checked) (CoherenceTree.withAngles_split_of box21991_5_checked box21991_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21991_7_checked box21991_8_checked) (CoherenceTree.withAngles_split_of box21991_9_checked box21991_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21991_11_checked box21991_12_checked) (CoherenceTree.withAngles_split_of box21991_13_checked box21991_14_checked))))

def case21991 : FaceCase 12 Order12.bounds tab12 where
  index := 21991
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJE,cKi,dhKL,dLG,eHIl,fkIJ",12,0x681000a04002040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0xeaa5845,0xbbc9a55,0xd451e55,0x95e064,0x8da674,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩
  orientation := row21991Orientation
  cuts := row21991Cuts
  tree := tree21991
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21991_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
