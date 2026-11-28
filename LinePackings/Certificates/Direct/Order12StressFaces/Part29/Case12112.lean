module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31

/-! # Ordered-face row 12112

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12112 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (.split (203972601091980) (box12112_0) (box12112_1)) (.split (204342036998912) (box12112_2) (box12112_3))) (.split (204896190859312) (.split (204711472905845) (box12112_4) (box12112_5)) (.split (205080908812778) (box12112_6) (box12112_7)))) (.split (206004498580110) (.split (205635062673177) (.split (205450344719711) (box12112_8) (box12112_9)) (.split (205819780626643) (box12112_10) (box12112_11))) (.split (206373934487043) (.split (206189216533576) (box12112_12) (box12112_13)) (.split (206558652440509) (box12112_14) (box12112_15))))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (.split (206928088347442) (box12112_16) (box12112_17)) (.split (207297524254374) (box12112_18) (box12112_19))) (.split (207851678114774) (.split (207666960161307) (box12112_20) (box12112_21)) (.split (208036396068240) (box12112_22) (box12112_23)))) (.split (208959985835573) (.split (208590549928640) (.split (208405831975173) (box12112_24) (box12112_25)) (.split (208775267882106) (box12112_26) (box12112_27))) (.split (209329421742506) (.split (209144703789039) (box12112_28) (box12112_29)) (.split (209514139695972) (box12112_30) (box12112_31)))))

theorem tree12112_checked : tree12112.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_0_checked box12112_1_checked) (CoherenceTree.withAngles_split_of box12112_2_checked box12112_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_4_checked box12112_5_checked) (CoherenceTree.withAngles_split_of box12112_6_checked box12112_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_8_checked box12112_9_checked) (CoherenceTree.withAngles_split_of box12112_10_checked box12112_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_12_checked box12112_13_checked) (CoherenceTree.withAngles_split_of box12112_14_checked box12112_15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_16_checked box12112_17_checked) (CoherenceTree.withAngles_split_of box12112_18_checked box12112_19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_20_checked box12112_21_checked) (CoherenceTree.withAngles_split_of box12112_22_checked box12112_23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_24_checked box12112_25_checked) (CoherenceTree.withAngles_split_of box12112_26_checked box12112_27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12112_28_checked box12112_29_checked) (CoherenceTree.withAngles_split_of box12112_30_checked box12112_31_checked)))))

def case12112 : FaceCase 12 Order12.bounds tab12 where
  index := 12112
  code := ⟨"12 bcd,ade,afg,ahib,bjk,ckI,cJl,dli,dhFj,eiG,eLf,gKh",12,0x814000014012100484001000401004145,[0x8aa20406,0xceb30806,0x8c03,0x1c613,0x69aaca16,0xadbbce16,0x8940c25,0x78cd235,0xc9c5445,0xb849a55,0x41c63,0x3e273,0x14bb6485,0x1365aa95,0x117de8a5,0x15b3a0b5]⟩
  orientation := row12112Orientation
  cuts := row12112Cuts
  tree := tree12112
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
