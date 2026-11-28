module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15

/-! # Ordered-face row 30654

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30654 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30654_0) (box30654_1)) (.split (204896190859312) (box30654_2) (box30654_3))) (.split (206004498580110) (.split (205635062673177) (box30654_4) (box30654_5)) (.split (206373934487043) (box30654_6) (box30654_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30654_8) (box30654_9)) (.split (207851678114774) (box30654_10) (box30654_11))) (.split (208959985835573) (.split (208590549928640) (box30654_12) (box30654_13)) (.split (209329421742506) (box30654_14) (box30654_15))))

theorem tree30654_checked : tree30654.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30654_0_checked box30654_1_checked) (CoherenceTree.withAngles_split_of box30654_2_checked box30654_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30654_4_checked box30654_5_checked) (CoherenceTree.withAngles_split_of box30654_6_checked box30654_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30654_8_checked box30654_9_checked) (CoherenceTree.withAngles_split_of box30654_10_checked box30654_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30654_12_checked box30654_13_checked) (CoherenceTree.withAngles_split_of box30654_14_checked box30654_15_checked))))

def case30654 : FaceCase 12 Order12.bounds tab12 where
  index := 30654
  code := ⟨"12 bcd,aef,agh,aij,bjH,bIg,cfkl,clEi,dhFK,dKLe,gIJ,gJh",12,0x214002840000140484008410400404045,[0x4628405,0x6838805,0x2448c05,0x79a4615,0x35b4a15,0x57c4e15,0xa8bd025,0x9741635,0x759844,0x6dde54,0x956064,0x8d2674,0x7de484,0x9d9c94,0x6522a4,0x855ab4,0xb4e8c4,0xacaed4]⟩
  orientation := row30654Orientation
  cuts := row30654Cuts
  tree := tree30654
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
