module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31

/-! # Ordered-face row 27686

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27686 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (.split (203972601091980) (box27686_0) (box27686_1)) (.split (204342036998912) (box27686_2) (box27686_3))) (.split (204896190859312) (.split (204711472905845) (box27686_4) (box27686_5)) (.split (205080908812778) (box27686_6) (box27686_7)))) (.split (206004498580110) (.split (205635062673177) (.split (205450344719711) (box27686_8) (box27686_9)) (.split (205819780626643) (box27686_10) (box27686_11))) (.split (206373934487043) (.split (206189216533576) (box27686_12) (box27686_13)) (.split (206558652440509) (box27686_14) (box27686_15))))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (.split (206928088347442) (box27686_16) (box27686_17)) (.split (207297524254374) (box27686_18) (box27686_19))) (.split (207851678114774) (.split (207666960161307) (box27686_20) (box27686_21)) (.split (208036396068240) (box27686_22) (box27686_23)))) (.split (208959985835573) (.split (208590549928640) (.split (208405831975173) (box27686_24) (box27686_25)) (.split (208775267882106) (box27686_26) (box27686_27))) (.split (209329421742506) (.split (209144703789039) (box27686_28) (box27686_29)) (.split (209514139695972) (box27686_30) (box27686_31)))))

theorem tree27686_checked : tree27686.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_0_checked box27686_1_checked) (CoherenceTree.withAngles_split_of box27686_2_checked box27686_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_4_checked box27686_5_checked) (CoherenceTree.withAngles_split_of box27686_6_checked box27686_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_8_checked box27686_9_checked) (CoherenceTree.withAngles_split_of box27686_10_checked box27686_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_12_checked box27686_13_checked) (CoherenceTree.withAngles_split_of box27686_14_checked box27686_15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_16_checked box27686_17_checked) (CoherenceTree.withAngles_split_of box27686_18_checked box27686_19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_20_checked box27686_21_checked) (CoherenceTree.withAngles_split_of box27686_22_checked box27686_23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_24_checked box27686_25_checked) (CoherenceTree.withAngles_split_of box27686_26_checked box27686_27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27686_28_checked box27686_29_checked) (CoherenceTree.withAngles_split_of box27686_30_checked box27686_31_checked)))))

def case27686 : FaceCase 12 Order12.bounds tab12 where
  index := 27686
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfl,cEK,dKL,dLe,fHI,gIJ",12,0x284000a10000140004008410400404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0xcb468a5,0x1585dab5]⟩
  orientation := row27686Orientation
  cuts := row27686Cuts
  tree := tree27686
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27686_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
