module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Box15

/-! # Ordered-face row 26050

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26050 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26050_0) (box26050_1)) (.split (204896190859312) (box26050_2) (box26050_3))) (.split (206004498580110) (.split (205635062673177) (box26050_4) (box26050_5)) (.split (206373934487043) (box26050_6) (box26050_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26050_8) (box26050_9)) (.split (207851678114774) (box26050_10) (box26050_11))) (.split (208959985835573) (.split (208590549928640) (box26050_12) (box26050_13)) (.split (209329421742506) (box26050_14) (box26050_15))))

theorem tree26050_checked : tree26050.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26050_0_checked box26050_1_checked) (CoherenceTree.withAngles_split_of box26050_2_checked box26050_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26050_4_checked box26050_5_checked) (CoherenceTree.withAngles_split_of box26050_6_checked box26050_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26050_8_checked box26050_9_checked) (CoherenceTree.withAngles_split_of box26050_10_checked box26050_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26050_12_checked box26050_13_checked) (CoherenceTree.withAngles_split_of box26050_14_checked box26050_15_checked))))

def case26050 : FaceCase 12 Order12.bounds tab12 where
  index := 26050
  code := ⟨"12 bcd,adef,agh,ahijb,bjk,bkl,cIJ,cKLd,dLG,dGe,eHf,fHI",12,0xa1000214002140204001400400404145,[0x1191b28407,0x338804,0x8c03,0x1c613,0xd77834a17,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d54cd846,0x1b2451e56,0x85dc64,0x936064,0x7da274,0x8b2674,0xb3e8a4,0xabaeb4]⟩
  orientation := row26050Orientation
  cuts := row26050Cuts
  tree := tree26050
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26050_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
