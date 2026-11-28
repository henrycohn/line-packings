module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15

/-! # Ordered-face row 27773

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27773 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27773_0) (box27773_1)) (.split (204896190859312) (box27773_2) (box27773_3))) (.split (206004498580110) (.split (205635062673177) (box27773_4) (box27773_5)) (.split (206373934487043) (box27773_6) (box27773_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27773_8) (box27773_9)) (.split (207851678114774) (box27773_10) (box27773_11))) (.split (208959985835573) (.split (208590549928640) (box27773_12) (box27773_13)) (.split (209329421742506) (box27773_14) (box27773_15))))

theorem tree27773_checked : tree27773.withAngles row27773Pattern row27773Orientation.signs row27773Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27773_0_checked box27773_1_checked) (CoherenceTree.withAngles_split_of box27773_2_checked box27773_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27773_4_checked box27773_5_checked) (CoherenceTree.withAngles_split_of box27773_6_checked box27773_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27773_8_checked box27773_9_checked) (CoherenceTree.withAngles_split_of box27773_10_checked box27773_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27773_12_checked box27773_13_checked) (CoherenceTree.withAngles_split_of box27773_14_checked box27773_15_checked))))

def case27773 : FaceCase 12 Order12.bounds tab12 where
  index := 27773
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bekg,cfl,cEi,dhK,dLe,fIl,gkJ",12,0x604000810000140404008410410404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x29023,0x3cd234,0x25633,0x1c99d9846,0x1b7921e56,0x12bd6065,0x11a5a675,0xaa45e85,0xe855695,0x65a8a4,0xaddab4]⟩
  orientation := row27773Orientation
  cuts := row27773Cuts
  tree := tree27773
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27773_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
