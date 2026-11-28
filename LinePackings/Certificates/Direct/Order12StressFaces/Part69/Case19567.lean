module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box15

/-! # Ordered-face row 19567

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19567 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box19567_0) (box19567_1)) (.split (204896190859312) (box19567_2) (box19567_3))) (.split (206004498580110) (.split (205635062673177) (box19567_4) (box19567_5)) (.split (206373934487043) (box19567_6) (box19567_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box19567_8) (box19567_9)) (.split (207851678114774) (box19567_10) (box19567_11))) (.split (208959985835573) (.split (208590549928640) (box19567_12) (box19567_13)) (.split (209329421742506) (box19567_14) (box19567_15))))

theorem tree19567_checked : tree19567.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19567_0_checked box19567_1_checked) (CoherenceTree.withAngles_split_of box19567_2_checked box19567_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19567_4_checked box19567_5_checked) (CoherenceTree.withAngles_split_of box19567_6_checked box19567_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19567_8_checked box19567_9_checked) (CoherenceTree.withAngles_split_of box19567_10_checked box19567_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19567_12_checked box19567_13_checked) (CoherenceTree.withAngles_split_of box19567_14_checked box19567_15_checked))))

def case19567 : FaceCase 12 Order12.bounds tab12 where
  index := 19567
  code := ⟨"12 bcd,adef,afg,ahib,bjGk,blc,cJEK,dKL,dLj,eiG,eGH,fHI",12,0xa1000284012100004001008401404145,[0x228404,0xceab0806,0x8c03,0x1c613,0x1aca14,0xada3ce16,0x8940c25,0x1567d1026,0x78cd235,0x13575d636,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0x51a83,0x36483,0x4d893,0x32a93]⟩
  orientation := row19567Orientation
  cuts := row19567Cuts
  tree := tree19567
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19567_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
