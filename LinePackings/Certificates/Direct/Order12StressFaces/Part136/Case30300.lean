module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box15

/-! # Ordered-face row 30300

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30300 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30300_0) (box30300_1)) (.split (204896190859312) (box30300_2) (box30300_3))) (.split (206004498580110) (.split (205635062673177) (box30300_4) (box30300_5)) (.split (206373934487043) (box30300_6) (box30300_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30300_8) (box30300_9)) (.split (207851678114774) (box30300_10) (box30300_11))) (.split (208959985835573) (.split (208590549928640) (box30300_12) (box30300_13)) (.split (209329421742506) (box30300_14) (box30300_15))))

theorem tree30300_checked : tree30300.withAngles row30300Pattern row30300Orientation.signs row30300Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30300_0_checked box30300_1_checked) (CoherenceTree.withAngles_split_of box30300_2_checked box30300_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30300_4_checked box30300_5_checked) (CoherenceTree.withAngles_split_of box30300_6_checked box30300_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30300_8_checked box30300_9_checked) (CoherenceTree.withAngles_split_of box30300_10_checked box30300_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30300_12_checked box30300_13_checked) (CoherenceTree.withAngles_split_of box30300_14_checked box30300_15_checked))))

def case30300 : FaceCase 12 Order12.bounds tab12 where
  index := 30300
  code := ⟨"12 bcd,aef,afg,ahi,biGj,bjkc,cIEl,dlK,dKGe,eLf,fHI,gJh",12,0x214000a10000500214001008401404045,[0x228404,0xceb30806,0x2440c05,0x78a4615,0x1aca14,0xadbbce16,0x549024,0x4cd634,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x95da84,0x36083,0x45893,0x65a694,0x147de4a5,0x13b3aab5]⟩
  orientation := row30300Orientation
  cuts := row30300Cuts
  tree := tree30300
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
