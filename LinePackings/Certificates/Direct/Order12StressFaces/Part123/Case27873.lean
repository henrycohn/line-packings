module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Box15

/-! # Ordered-face row 27873

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27873 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27873_0) (box27873_1)) (.split (204896190859312) (box27873_2) (box27873_3))) (.split (206004498580110) (.split (205635062673177) (box27873_4) (box27873_5)) (.split (206373934487043) (box27873_6) (box27873_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27873_8) (box27873_9)) (.split (207851678114774) (box27873_10) (box27873_11))) (.split (208959985835573) (.split (208590549928640) (box27873_12) (box27873_13)) (.split (209329421742506) (box27873_14) (box27873_15))))

theorem tree27873_checked : tree27873.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27873_0_checked box27873_1_checked) (CoherenceTree.withAngles_split_of box27873_2_checked box27873_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27873_4_checked box27873_5_checked) (CoherenceTree.withAngles_split_of box27873_6_checked box27873_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27873_8_checked box27873_9_checked) (CoherenceTree.withAngles_split_of box27873_10_checked box27873_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27873_12_checked box27873_13_checked) (CoherenceTree.withAngles_split_of box27873_14_checked box27873_15_checked))))

def case27873 : FaceCase 12 Order12.bounds tab12 where
  index := 27873
  code := ⟨"12 bcd,adef,agh,aijb,bjkH,blg,cfK,cEi,dhL,dLke,ejG,fIJ",12,0x281001084000140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x1568bd026,0x3cd234,0x12e85d636,0xe4d5845,0xda21e55,0x95e064,0x8da674,0x52483,0x4ea93,0xcaceca5,0x17951ab5]⟩
  orientation := row27873Orientation
  cuts := row27873Cuts
  tree := tree27873
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27873_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
