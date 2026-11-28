module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Box13

/-! # Ordered-face row 27517

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27517 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27517_0) (box27517_1)) (.split (206004498580110) (.split (205635062673177) (box27517_2) (box27517_3)) (.split (206373934487043) (box27517_4) (box27517_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27517_6) (box27517_7)) (.split (207851678114774) (box27517_8) (box27517_9))) (.split (208959985835573) (.split (208590549928640) (box27517_10) (box27517_11)) (.split (209329421742506) (box27517_12) (box27517_13))))

theorem tree27517_checked : tree27517.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27517_0_checked box27517_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27517_2_checked box27517_3_checked) (CoherenceTree.withAngles_split_of box27517_4_checked box27517_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27517_6_checked box27517_7_checked) (CoherenceTree.withAngles_split_of box27517_8_checked box27517_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27517_10_checked box27517_11_checked) (CoherenceTree.withAngles_split_of box27517_12_checked box27517_13_checked))))

def case27517 : FaceCase 12 Order12.bounds tab12 where
  index := 27517
  code := ⟨"12 bcd,adef,agh,aijb,bjGH,bkl,clE,cEKi,dhK,dLe,fHIl,fkJg",12,0x605000a10000140404008408400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x725844,0x6a1e54,0x12bd6065,0x11a5a675,0x6de484,0x9d9894,0x5a8a3,0x56eb3,0x42ae3,0x522f3]⟩
  orientation := row27517Orientation
  cuts := row27517Cuts
  tree := tree27517
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27517_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
