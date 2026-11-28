module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Box15

/-! # Ordered-face row 27789

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27789 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27789_0) (box27789_1)) (.split (204896190859312) (box27789_2) (box27789_3))) (.split (206004498580110) (.split (205635062673177) (box27789_4) (box27789_5)) (.split (206373934487043) (box27789_6) (box27789_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27789_8) (box27789_9)) (.split (207851678114774) (box27789_10) (box27789_11))) (.split (208959985835573) (.split (208590549928640) (box27789_12) (box27789_13)) (.split (209329421742506) (box27789_14) (box27789_15))))

theorem tree27789_checked : tree27789.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27789_0_checked box27789_1_checked) (CoherenceTree.withAngles_split_of box27789_2_checked box27789_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27789_4_checked box27789_5_checked) (CoherenceTree.withAngles_split_of box27789_6_checked box27789_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27789_8_checked box27789_9_checked) (CoherenceTree.withAngles_split_of box27789_10_checked box27789_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27789_12_checked box27789_13_checked) (CoherenceTree.withAngles_split_of box27789_14_checked box27789_15_checked))))

def case27789 : FaceCase 12 Order12.bounds tab12 where
  index := 27789
  code := ⟨"12 bcd,adef,agh,aijb,bjHk,bkl,clJ,cEK,dKL,dLGe,eHIf,fIJg",12,0x285000a14002140004008400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0x551024,0x3cd234,0x4d5634,0xe4cd845,0xd921e55,0x95e064,0x8da674,0x51e83,0x3aa93,0xb468a4,0xac2eb4,0x4ecc3,0x5e4d3]⟩
  orientation := row27789Orientation
  cuts := row27789Cuts
  tree := tree27789
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27789_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
