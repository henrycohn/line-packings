module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31

/-! # Ordered-face row 30328

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30328 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (.split (203972601091980) (box30328_0) (box30328_1)) (.split (204342036998912) (box30328_2) (box30328_3))) (.split (204896190859312) (.split (204711472905845) (box30328_4) (box30328_5)) (.split (205080908812778) (box30328_6) (box30328_7)))) (.split (206004498580110) (.split (205635062673177) (.split (205450344719711) (box30328_8) (box30328_9)) (.split (205819780626643) (box30328_10) (box30328_11))) (.split (206373934487043) (.split (206189216533576) (box30328_12) (box30328_13)) (.split (206558652440509) (box30328_14) (box30328_15))))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (.split (206928088347442) (box30328_16) (box30328_17)) (.split (207297524254374) (box30328_18) (box30328_19))) (.split (207851678114774) (.split (207666960161307) (box30328_20) (box30328_21)) (.split (208036396068240) (box30328_22) (box30328_23)))) (.split (208959985835573) (.split (208590549928640) (.split (208405831975173) (box30328_24) (box30328_25)) (.split (208775267882106) (box30328_26) (box30328_27))) (.split (209329421742506) (.split (209144703789039) (box30328_28) (box30328_29)) (.split (209514139695972) (box30328_30) (box30328_31)))))

theorem tree30328_checked : tree30328.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_0_checked box30328_1_checked) (CoherenceTree.withAngles_split_of box30328_2_checked box30328_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_4_checked box30328_5_checked) (CoherenceTree.withAngles_split_of box30328_6_checked box30328_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_8_checked box30328_9_checked) (CoherenceTree.withAngles_split_of box30328_10_checked box30328_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_12_checked box30328_13_checked) (CoherenceTree.withAngles_split_of box30328_14_checked box30328_15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_16_checked box30328_17_checked) (CoherenceTree.withAngles_split_of box30328_18_checked box30328_19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_20_checked box30328_21_checked) (CoherenceTree.withAngles_split_of box30328_22_checked box30328_23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_24_checked box30328_25_checked) (CoherenceTree.withAngles_split_of box30328_26_checked box30328_27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30328_28_checked box30328_29_checked) (CoherenceTree.withAngles_split_of box30328_30_checked box30328_31_checked)))))

def case30328 : FaceCase 12 Order12.bounds tab12 where
  index := 30328
  code := ⟨"12 bcd,aef,afg,ahi,bij,bklc,clJ,dKL,dLe,eGk,fjH,fHIg",12,0xa5001210002100014001000401404045,[0x228404,0x19d59b0807,0x2440c05,0x78a4615,0x1aca14,0x15b2a3ce17,0xaa49025,0x99d5635,0x659444,0x5dda54,0x85dc64,0x7da274,0x126de085,0x11b32695,0xb3e8a4,0xabaeb4]⟩
  orientation := row30328Orientation
  cuts := row30328Cuts
  tree := tree30328
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30328_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
