module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27135Box15

/-! # Ordered-face row 27135

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27135 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27135_0) (box27135_1)) (.split (204896190859312) (box27135_2) (box27135_3))) (.split (206004498580110) (.split (205635062673177) (box27135_4) (box27135_5)) (.split (206373934487043) (box27135_6) (box27135_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27135_8) (box27135_9)) (.split (207851678114774) (box27135_10) (box27135_11))) (.split (208959985835573) (.split (208590549928640) (box27135_12) (box27135_13)) (.split (209329421742506) (box27135_14) (box27135_15))))

theorem tree27135_checked : tree27135.withAngles row27135Pattern row27135Orientation.signs row27135Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27135_0_checked box27135_1_checked) (CoherenceTree.withAngles_split_of box27135_2_checked box27135_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27135_4_checked box27135_5_checked) (CoherenceTree.withAngles_split_of box27135_6_checked box27135_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27135_8_checked box27135_9_checked) (CoherenceTree.withAngles_split_of box27135_10_checked box27135_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27135_12_checked box27135_13_checked) (CoherenceTree.withAngles_split_of box27135_14_checked box27135_15_checked))))

def case27135 : FaceCase 12 Order12.bounds tab12 where
  index := 27135
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bkl,clJ,cKi,dhL,eGk,ejHf,fIg",12,0x85001214002100404000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0xeacd845,0xd951e55,0x1126de066,0x23664d276,0x52483,0x4ea93,0x168be8a5,0x15742eb5]⟩
  orientation := row27135Orientation
  cuts := row27135Cuts
  tree := tree27135
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
