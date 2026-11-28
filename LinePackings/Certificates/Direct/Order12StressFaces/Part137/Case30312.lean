module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15

/-! # Ordered-face row 30312

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30312 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30312_0) (box30312_1)) (.split (204896190859312) (box30312_2) (box30312_3))) (.split (206004498580110) (.split (205635062673177) (box30312_4) (box30312_5)) (.split (206373934487043) (box30312_6) (box30312_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30312_8) (box30312_9)) (.split (207851678114774) (box30312_10) (box30312_11))) (.split (208959985835573) (.split (208590549928640) (box30312_12) (box30312_13)) (.split (209329421742506) (box30312_14) (box30312_15))))

theorem tree30312_checked : tree30312.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30312_0_checked box30312_1_checked) (CoherenceTree.withAngles_split_of box30312_2_checked box30312_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30312_4_checked box30312_5_checked) (CoherenceTree.withAngles_split_of box30312_6_checked box30312_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30312_8_checked box30312_9_checked) (CoherenceTree.withAngles_split_of box30312_10_checked box30312_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30312_12_checked box30312_13_checked) (CoherenceTree.withAngles_split_of box30312_14_checked box30312_15_checked))))

def case30312 : FaceCase 12 Order12.bounds tab12 where
  index := 30312
  code := ⟨"12 bcd,aef,afg,ahi,bij,bjHkc,ckl,dlF,dKe,eLf,fIg,gJh",12,0x214000850000500014021000401404045,[0x228404,0xceb30806,0x2440c05,0x78a4615,0x1aca14,0xadbbce16,0x549024,0x4cd634,0x651444,0x5d5a54,0x10aadc65,0xf552275,0x2576d6086,0x23465a696,0x7de4a4,0x9d9cb4]⟩
  orientation := row30312Orientation
  cuts := row30312Cuts
  tree := tree30312
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
