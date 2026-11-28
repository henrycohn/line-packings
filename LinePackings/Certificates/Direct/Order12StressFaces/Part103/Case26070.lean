module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Box14

/-! # Ordered-face row 26070

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26070 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box26070_0) (.split (204896190859312) (box26070_1) (box26070_2))) (.split (206004498580110) (.split (205635062673177) (box26070_3) (box26070_4)) (.split (206373934487043) (box26070_5) (box26070_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26070_7) (box26070_8)) (.split (207851678114774) (box26070_9) (box26070_10))) (.split (208959985835573) (.split (208590549928640) (box26070_11) (box26070_12)) (.split (209329421742506) (box26070_13) (box26070_14))))

theorem tree26070_checked : tree26070.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26070_0_checked (CoherenceTree.withAngles_split_of box26070_1_checked box26070_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26070_3_checked box26070_4_checked) (CoherenceTree.withAngles_split_of box26070_5_checked box26070_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26070_7_checked box26070_8_checked) (CoherenceTree.withAngles_split_of box26070_9_checked box26070_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26070_11_checked box26070_12_checked) (CoherenceTree.withAngles_split_of box26070_13_checked box26070_14_checked))))

def case26070 : FaceCase 12 Order12.bounds tab12 where
  index := 26070
  code := ⟨"12 bcd,adef,agh,ahijb,bjk,bkl,clJ,cKd,dKL,dGe,eHIf,fIg",12,0x85000a14002140004001400400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d54cd846,0x1b2451e56,0x855c64,0x126de065,0x7d2274,0x11b32675,0xb468a4,0xac2eb4]⟩
  orientation := row26070Orientation
  cuts := row26070Cuts
  tree := tree26070
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26070_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
