module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15

/-! # Ordered-face row 27768

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27768 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27768_0) (box27768_1)) (.split (204896190859312) (box27768_2) (box27768_3))) (.split (206004498580110) (.split (205635062673177) (box27768_4) (box27768_5)) (.split (206373934487043) (box27768_6) (box27768_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27768_8) (box27768_9)) (.split (207851678114774) (box27768_10) (box27768_11))) (.split (208959985835573) (.split (208590549928640) (box27768_12) (box27768_13)) (.split (209329421742506) (box27768_14) (box27768_15))))

theorem tree27768_checked : tree27768.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27768_0_checked box27768_1_checked) (CoherenceTree.withAngles_split_of box27768_2_checked box27768_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27768_4_checked box27768_5_checked) (CoherenceTree.withAngles_split_of box27768_6_checked box27768_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27768_8_checked box27768_9_checked) (CoherenceTree.withAngles_split_of box27768_10_checked box27768_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27768_12_checked box27768_13_checked) (CoherenceTree.withAngles_split_of box27768_14_checked box27768_15_checked))))

def case27768 : FaceCase 12 Order12.bounds tab12 where
  index := 27768
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,bekg,cfl,cEK,dKL,dLe,fHI,gIJ",12,0x284000a10000140004008410410404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0x29023,0x3cd234,0x25633,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0x551e84,0x755694,0xcb468a5,0x1585dab5]⟩
  orientation := row27768Orientation
  cuts := row27768Cuts
  tree := tree27768
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27768_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
