module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15

/-! # Ordered-face row 27943

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27943 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27943_0) (box27943_1)) (.split (204896190859312) (box27943_2) (box27943_3))) (.split (206004498580110) (.split (205635062673177) (box27943_4) (box27943_5)) (.split (206373934487043) (box27943_6) (box27943_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27943_8) (box27943_9)) (.split (207851678114774) (box27943_10) (box27943_11))) (.split (208959985835573) (.split (208590549928640) (box27943_12) (box27943_13)) (.split (209329421742506) (box27943_14) (box27943_15))))

theorem tree27943_checked : tree27943.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27943_0_checked box27943_1_checked) (CoherenceTree.withAngles_split_of box27943_2_checked box27943_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27943_4_checked box27943_5_checked) (CoherenceTree.withAngles_split_of box27943_6_checked box27943_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27943_8_checked box27943_9_checked) (CoherenceTree.withAngles_split_of box27943_10_checked box27943_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27943_12_checked box27943_13_checked) (CoherenceTree.withAngles_split_of box27943_14_checked box27943_15_checked))))

def case27943 : FaceCase 12 Order12.bounds tab12 where
  index := 27943
  code := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cflK,cEi,dhL,dLk,ejG,fIJg",12,0x285001084000040404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0x1568bd026,0x79d5235,0x12e85d636,0xe4d5845,0xda21e55,0x95e064,0x8da674,0x32ca3,0x5dab3,0xacecc4,0xbca8d4]⟩
  orientation := row27943Orientation
  cuts := row27943Cuts
  tree := tree27943
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27943_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
