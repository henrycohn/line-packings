module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15

/-! # Ordered-face row 27919

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27919 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27919_0) (box27919_1)) (.split (204896190859312) (box27919_2) (box27919_3))) (.split (206004498580110) (.split (205635062673177) (box27919_4) (box27919_5)) (.split (206373934487043) (box27919_6) (box27919_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27919_8) (box27919_9)) (.split (207851678114774) (box27919_10) (box27919_11))) (.split (208959985835573) (.split (208590549928640) (box27919_12) (box27919_13)) (.split (209329421742506) (box27919_14) (box27919_15))))

theorem tree27919_checked : tree27919.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27919_0_checked box27919_1_checked) (CoherenceTree.withAngles_split_of box27919_2_checked box27919_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27919_4_checked box27919_5_checked) (CoherenceTree.withAngles_split_of box27919_6_checked box27919_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27919_8_checked box27919_9_checked) (CoherenceTree.withAngles_split_of box27919_10_checked box27919_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27919_12_checked box27919_13_checked) (CoherenceTree.withAngles_split_of box27919_14_checked box27919_15_checked))))

def case27919 : FaceCase 12 Order12.bounds tab12 where
  index := 27919
  code := ⟨"12 bcd,adef,agh,aijb,bkH,bHl,clK,cEFi,dhL,dLk,ejG,fIJg",12,0x285001084000040404028400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x53d024,0x79d5235,0x4b9634,0xe4d5845,0xda21e55,0x95e064,0x8da674,0xb45ea4,0x742eb4,0xacecc4,0xbca8d4]⟩
  orientation := row27919Orientation
  cuts := row27919Cuts
  tree := tree27919
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27919_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
