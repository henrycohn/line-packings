module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Box14

/-! # Ordered-face row 27973

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27973 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27973_0) (.split (204896190859312) (box27973_1) (box27973_2))) (.split (206004498580110) (.split (205635062673177) (box27973_3) (box27973_4)) (.split (206373934487043) (box27973_5) (box27973_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27973_7) (box27973_8)) (.split (207851678114774) (box27973_9) (box27973_10))) (.split (208959985835573) (.split (208590549928640) (box27973_11) (box27973_12)) (.split (209329421742506) (box27973_13) (box27973_14))))

theorem tree27973_checked : tree27973.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27973_0_checked (CoherenceTree.withAngles_split_of box27973_1_checked box27973_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27973_3_checked box27973_4_checked) (CoherenceTree.withAngles_split_of box27973_5_checked box27973_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27973_7_checked box27973_8_checked) (CoherenceTree.withAngles_split_of box27973_9_checked box27973_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27973_11_checked box27973_12_checked) (CoherenceTree.withAngles_split_of box27973_13_checked box27973_14_checked))))

def case27973 : FaceCase 12 Order12.bounds tab12 where
  index := 27973
  code := ⟨"12 bcd,adef,agh,aijb,bkHf,belg,cfJ,cKEi,dhL,dLGk,ejH,fIJ",12,0x281001204002040404008410410404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0x29023,0x79d5235,0x25633,0xeacd845,0xd951e55,0x95e064,0x8da674,0xab45e85,0x3e883,0xe85d695,0x55c93,0x64eca4,0xbc9ab4]⟩
  orientation := row27973Orientation
  cuts := row27973Cuts
  tree := tree27973
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27973_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
