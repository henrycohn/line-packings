module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Box15

/-! # Ordered-face row 18976

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree18976 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box18976_0) (box18976_1)) (.split (204896190859312) (box18976_2) (box18976_3))) (.split (206004498580110) (.split (205635062673177) (box18976_4) (box18976_5)) (.split (206373934487043) (box18976_6) (box18976_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box18976_8) (box18976_9)) (.split (207851678114774) (box18976_10) (box18976_11))) (.split (208959985835573) (.split (208590549928640) (box18976_12) (box18976_13)) (.split (209329421742506) (box18976_14) (box18976_15))))

theorem tree18976_checked : tree18976.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18976_0_checked box18976_1_checked) (CoherenceTree.withAngles_split_of box18976_2_checked box18976_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18976_4_checked box18976_5_checked) (CoherenceTree.withAngles_split_of box18976_6_checked box18976_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18976_8_checked box18976_9_checked) (CoherenceTree.withAngles_split_of box18976_10_checked box18976_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box18976_12_checked box18976_13_checked) (CoherenceTree.withAngles_split_of box18976_14_checked box18976_15_checked))))

def case18976 : FaceCase 12 Order12.bounds tab12 where
  index := 18976
  code := ⟨"12 bcd,adef,afg,ahib,bij,bklc,cIJ,dKL,dLGe,eGk,fjH,fHI",12,0xa1001210002100214001000401404145,[0x228404,0x19d59b0807,0x8c03,0x1c613,0x1aca14,0x15b2a3ce17,0x440c24,0xaa49025,0x3c5234,0x99d5635,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x8b2694,0xb3e8a4,0xabaeb4]⟩
  orientation := row18976Orientation
  cuts := row18976Cuts
  tree := tree18976
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree18976_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
