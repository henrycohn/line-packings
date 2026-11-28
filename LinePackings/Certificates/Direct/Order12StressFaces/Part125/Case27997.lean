module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Box15

/-! # Ordered-face row 27997

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27997 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27997_0) (box27997_1)) (.split (204896190859312) (box27997_2) (box27997_3))) (.split (206004498580110) (.split (205635062673177) (box27997_4) (box27997_5)) (.split (206373934487043) (box27997_6) (box27997_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27997_8) (box27997_9)) (.split (207851678114774) (box27997_10) (box27997_11))) (.split (208959985835573) (.split (208590549928640) (box27997_12) (box27997_13)) (.split (209329421742506) (box27997_14) (box27997_15))))

theorem tree27997_checked : tree27997.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27997_0_checked box27997_1_checked) (CoherenceTree.withAngles_split_of box27997_2_checked box27997_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27997_4_checked box27997_5_checked) (CoherenceTree.withAngles_split_of box27997_6_checked box27997_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27997_8_checked box27997_9_checked) (CoherenceTree.withAngles_split_of box27997_10_checked box27997_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27997_12_checked box27997_13_checked) (CoherenceTree.withAngles_split_of box27997_14_checked box27997_15_checked))))

def case27997 : FaceCase 12 Order12.bounds tab12 where
  index := 27997
  code := ⟨"12 bcd,adef,agh,aijeb,bdGH,bkl,cJE,cEK,dKL,dLG,fHI,fIJ",12,0x281000a10002040004008408400444145,[0x1193b28407,0xd0ab8806,0x8c03,0x1c613,0xd77934a17,0xafa44e16,0x20c23,0xaa3d025,0x1d233,0x9755635,0x725844,0x6a1e54,0x95e064,0x436464,0x9b1274,0x8da674,0xb468a4,0xac2eb4]⟩
  orientation := row27997Orientation
  cuts := row27997Cuts
  tree := tree27997
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
