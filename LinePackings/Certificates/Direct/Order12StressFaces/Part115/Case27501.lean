module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27501Box12

/-! # Ordered-face row 27501

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27501 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27501_0) (box27501_1)) (.split (204896190859312) (box27501_2) (box27501_3))) (.split (206004498580110) (.split (205635062673177) (box27501_4) (box27501_5)) (.split (206373934487043) (box27501_6) (box27501_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27501_8) (box27501_9)) (box27501_10)) (.split (208959985835573) (box27501_11) (box27501_12)))

theorem tree27501_checked : tree27501.withAngles row27501Pattern row27501Orientation.signs row27501Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27501_0_checked box27501_1_checked) (CoherenceTree.withAngles_split_of box27501_2_checked box27501_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27501_4_checked box27501_5_checked) (CoherenceTree.withAngles_split_of box27501_6_checked box27501_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27501_8_checked box27501_9_checked) box27501_10_checked) (CoherenceTree.withAngles_split_of box27501_11_checked box27501_12_checked)))

def case27501 : FaceCase 12 Order12.bounds tab12 where
  index := 27501
  code := ⟨"12 bcd,adef,agh,aijb,bjGH,bHkl,clE,cEFi,dhK,dKe,fIJl,fkg",12,0x405002810000140404028408400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x956064,0x8d2674,0xdbd6485,0x13a59895,0xa45ea4,0x5a8a3,0x742ab4,0x56eb3]⟩
  orientation := row27501Orientation
  cuts := row27501Cuts
  tree := tree27501
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27501_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
