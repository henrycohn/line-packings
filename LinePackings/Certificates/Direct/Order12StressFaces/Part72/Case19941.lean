module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31

/-! # Ordered-face row 19941

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19941 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (.split (203972601091980) (box19941_0) (box19941_1)) (.split (204342036998912) (box19941_2) (box19941_3))) (.split (204896190859312) (.split (204711472905845) (box19941_4) (box19941_5)) (.split (205080908812778) (box19941_6) (box19941_7)))) (.split (206004498580110) (.split (205635062673177) (.split (205450344719711) (box19941_8) (box19941_9)) (.split (205819780626643) (box19941_10) (box19941_11))) (.split (206373934487043) (.split (206189216533576) (box19941_12) (box19941_13)) (.split (206558652440509) (box19941_14) (box19941_15))))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (.split (206928088347442) (box19941_16) (box19941_17)) (.split (207297524254374) (box19941_18) (box19941_19))) (.split (207851678114774) (.split (207666960161307) (box19941_20) (box19941_21)) (.split (208036396068240) (box19941_22) (box19941_23)))) (.split (208959985835573) (.split (208590549928640) (.split (208405831975173) (box19941_24) (box19941_25)) (.split (208775267882106) (box19941_26) (box19941_27))) (.split (209329421742506) (.split (209144703789039) (box19941_28) (box19941_29)) (.split (209514139695972) (box19941_30) (box19941_31)))))

theorem tree19941_checked : tree19941.withAngles row19941Pattern row19941Orientation.signs row19941Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_0_checked box19941_1_checked) (CoherenceTree.withAngles_split_of box19941_2_checked box19941_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_4_checked box19941_5_checked) (CoherenceTree.withAngles_split_of box19941_6_checked box19941_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_8_checked box19941_9_checked) (CoherenceTree.withAngles_split_of box19941_10_checked box19941_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_12_checked box19941_13_checked) (CoherenceTree.withAngles_split_of box19941_14_checked box19941_15_checked)))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_16_checked box19941_17_checked) (CoherenceTree.withAngles_split_of box19941_18_checked box19941_19_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_20_checked box19941_21_checked) (CoherenceTree.withAngles_split_of box19941_22_checked box19941_23_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_24_checked box19941_25_checked) (CoherenceTree.withAngles_split_of box19941_26_checked box19941_27_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19941_28_checked box19941_29_checked) (CoherenceTree.withAngles_split_of box19941_30_checked box19941_31_checked)))))

def case19941 : FaceCase 12 Order12.bounds tab12 where
  index := 19941
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,cJh,dgK,dLj,eiG,eHl,fkI",12,0x481000204012100004041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0xab51025,0x78cd235,0x9add635,0x1938d9446,0x177849a56,0x10bd5c65,0xfa5a275,0x147b6485,0x1363aa95]⟩
  orientation := row19941Orientation
  cuts := row19941Cuts
  tree := tree19941
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19941_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
