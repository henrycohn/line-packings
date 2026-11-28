module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26076Box13

/-! # Ordered-face row 26076

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26076 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box26076_0) (box26076_1)) (.split (206004498580110) (.split (205635062673177) (box26076_2) (box26076_3)) (.split (206373934487043) (box26076_4) (box26076_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26076_6) (box26076_7)) (.split (207851678114774) (box26076_8) (box26076_9))) (.split (208959985835573) (.split (208590549928640) (box26076_10) (box26076_11)) (.split (209329421742506) (box26076_12) (box26076_13))))

theorem tree26076_checked : tree26076.withAngles row26076Pattern row26076Orientation.signs row26076Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26076_0_checked box26076_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26076_2_checked box26076_3_checked) (CoherenceTree.withAngles_split_of box26076_4_checked box26076_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26076_6_checked box26076_7_checked) (CoherenceTree.withAngles_split_of box26076_8_checked box26076_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26076_10_checked box26076_11_checked) (CoherenceTree.withAngles_split_of box26076_12_checked box26076_13_checked))))

def case26076 : FaceCase 12 Order12.bounds tab12 where
  index := 26076
  code := ⟨"12 bcd,adef,agh,ahijb,bjk,bkl,clJ,cKid,dhL,dGe,eHf,fIg",12,0x85000214002140404001400400404145,[0x8cb28406,0x338804,0x8c03,0x1c613,0x6bbb4a16,0x2bce14,0x448c24,0x551024,0x3cd234,0x4d5634,0x1d54cd846,0x1b2451e56,0x41c63,0x126de065,0x3e273,0x11b32675,0x168be8a5,0x15742eb5]⟩
  orientation := row26076Orientation
  cuts := row26076Cuts
  tree := tree26076
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26076_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
