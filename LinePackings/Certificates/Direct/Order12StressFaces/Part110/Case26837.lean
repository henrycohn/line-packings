module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Box14

/-! # Ordered-face row 26837

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26837 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box26837_0) (.split (204896190859312) (box26837_1) (box26837_2))) (.split (206004498580110) (.split (205635062673177) (box26837_3) (box26837_4)) (.split (206373934487043) (box26837_5) (box26837_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26837_7) (box26837_8)) (.split (207851678114774) (box26837_9) (box26837_10))) (.split (208959985835573) (.split (208590549928640) (box26837_11) (box26837_12)) (.split (209329421742506) (box26837_13) (box26837_14))))

theorem tree26837_checked : tree26837.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26837_0_checked (CoherenceTree.withAngles_split_of box26837_1_checked box26837_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26837_3_checked box26837_4_checked) (CoherenceTree.withAngles_split_of box26837_5_checked box26837_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26837_7_checked box26837_8_checked) (CoherenceTree.withAngles_split_of box26837_9_checked box26837_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26837_11_checked box26837_12_checked) (CoherenceTree.withAngles_split_of box26837_13_checked box26837_14_checked))))

def case26837 : FaceCase 12 Order12.bounds tab12 where
  index := 26837
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bkg,cflJ,cJK,dLe,eGH,fHl,gkI",12,0x48400021000a100014000410400444145,[0x4628405,0x1a17ab8807,0x8c03,0x1c613,0x35b4a15,0x15f4b44e17,0x20c23,0x1547c9026,0x1d233,0x133755636,0x74d844,0x6c9e54,0x22063,0x45273,0x126de085,0x11b32695,0x65a8a4,0xaddab4]⟩
  orientation := row26837Orientation
  cuts := row26837Cuts
  tree := tree26837
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26837_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
