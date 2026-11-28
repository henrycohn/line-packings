module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15

/-! # Ordered-face row 27923

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27923 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27923_0) (box27923_1)) (.split (204896190859312) (box27923_2) (box27923_3))) (.split (206004498580110) (.split (205635062673177) (box27923_4) (box27923_5)) (.split (206373934487043) (box27923_6) (box27923_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27923_8) (box27923_9)) (.split (207851678114774) (box27923_10) (box27923_11))) (.split (208959985835573) (.split (208590549928640) (box27923_12) (box27923_13)) (.split (209329421742506) (box27923_14) (box27923_15))))

theorem tree27923_checked : tree27923.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27923_0_checked box27923_1_checked) (CoherenceTree.withAngles_split_of box27923_2_checked box27923_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27923_4_checked box27923_5_checked) (CoherenceTree.withAngles_split_of box27923_6_checked box27923_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27923_8_checked box27923_9_checked) (CoherenceTree.withAngles_split_of box27923_10_checked box27923_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27923_12_checked box27923_13_checked) (CoherenceTree.withAngles_split_of box27923_14_checked box27923_15_checked))))

def case27923 : FaceCase 12 Order12.bounds tab12 where
  index := 27923
  code := ⟨"12 bcd,adef,agh,aijb,bkH,bHl,clK,cEFi,dhLj,dik,ejG,fIg",12,0x85001084010040404028400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x53d024,0x79d5235,0x4b9634,0xe4d5845,0xda21e55,0x4a063,0x46673,0xb45ea4,0x742eb4,0x159c6cc5,0x1784a8d5]⟩
  orientation := row27923Orientation
  cuts := row27923Cuts
  tree := tree27923
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27923_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
