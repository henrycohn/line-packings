module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Box15

/-! # Ordered-face row 27784

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27784 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27784_0) (box27784_1)) (.split (204896190859312) (box27784_2) (box27784_3))) (.split (206004498580110) (.split (205635062673177) (box27784_4) (box27784_5)) (.split (206373934487043) (box27784_6) (box27784_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27784_8) (box27784_9)) (.split (207851678114774) (box27784_10) (box27784_11))) (.split (208959985835573) (.split (208590549928640) (box27784_12) (box27784_13)) (.split (209329421742506) (box27784_14) (box27784_15))))

theorem tree27784_checked : tree27784.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27784_0_checked box27784_1_checked) (CoherenceTree.withAngles_split_of box27784_2_checked box27784_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27784_4_checked box27784_5_checked) (CoherenceTree.withAngles_split_of box27784_6_checked box27784_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27784_8_checked box27784_9_checked) (CoherenceTree.withAngles_split_of box27784_10_checked box27784_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27784_12_checked box27784_13_checked) (CoherenceTree.withAngles_split_of box27784_14_checked box27784_15_checked))))

def case27784 : FaceCase 12 Order12.bounds tab12 where
  index := 27784
  code := ⟨"12 bcd,adef,agh,aijb,bjHk,bkg,cfl,cEKi,dhKL,dLe,eHIf,gIJ",12,0x284000a14000140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0x551024,0x3cd234,0x4d5634,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0x51e83,0x3aa93,0xcb468a5,0x1585dab5,0x42ae3,0x522f3]⟩
  orientation := row27784Orientation
  cuts := row27784Cuts
  tree := tree27784
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
