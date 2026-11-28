module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15

/-! # Ordered-face row 27924

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27924 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27924_0) (box27924_1)) (.split (204896190859312) (box27924_2) (box27924_3))) (.split (206004498580110) (.split (205635062673177) (box27924_4) (box27924_5)) (.split (206373934487043) (box27924_6) (box27924_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27924_8) (box27924_9)) (.split (207851678114774) (box27924_10) (box27924_11))) (.split (208959985835573) (.split (208590549928640) (box27924_12) (box27924_13)) (.split (209329421742506) (box27924_14) (box27924_15))))

theorem tree27924_checked : tree27924.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27924_0_checked box27924_1_checked) (CoherenceTree.withAngles_split_of box27924_2_checked box27924_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27924_4_checked box27924_5_checked) (CoherenceTree.withAngles_split_of box27924_6_checked box27924_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27924_8_checked box27924_9_checked) (CoherenceTree.withAngles_split_of box27924_10_checked box27924_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27924_12_checked box27924_13_checked) (CoherenceTree.withAngles_split_of box27924_14_checked box27924_15_checked))))

def case27924 : FaceCase 12 Order12.bounds tab12 where
  index := 27924
  code := ⟨"12 bcd,adef,agh,aijb,bkH,bHl,clK,cEFi,dhj,diLk,ejG,fJg",12,0x205001084010040404028400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x8a48c25,0x53d024,0x79d5235,0x4b9634,0xe4d5845,0xda21e55,0x4a063,0x46673,0x169c5ea5,0xe84aeb5,0xacecc4,0xbca8d4]⟩
  orientation := row27924Orientation
  cuts := row27924Cuts
  tree := tree27924
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27924_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
