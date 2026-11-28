module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15

/-! # Ordered-face row 19921

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree19921 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box19921_0) (box19921_1)) (.split (204896190859312) (box19921_2) (box19921_3))) (.split (206004498580110) (.split (205635062673177) (box19921_4) (box19921_5)) (.split (206373934487043) (box19921_6) (box19921_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box19921_8) (box19921_9)) (.split (207851678114774) (box19921_10) (box19921_11))) (.split (208959985835573) (.split (208590549928640) (box19921_12) (box19921_13)) (.split (209329421742506) (box19921_14) (box19921_15))))

theorem tree19921_checked : tree19921.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19921_0_checked box19921_1_checked) (CoherenceTree.withAngles_split_of box19921_2_checked box19921_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19921_4_checked box19921_5_checked) (CoherenceTree.withAngles_split_of box19921_6_checked box19921_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19921_8_checked box19921_9_checked) (CoherenceTree.withAngles_split_of box19921_10_checked box19921_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box19921_12_checked box19921_13_checked) (CoherenceTree.withAngles_split_of box19921_14_checked box19921_15_checked))))

def case19921 : FaceCase 12 Order12.bounds tab12 where
  index := 19921
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,cJK,dKL,dLj,eiG,eGHl,fkHI",12,0x4a1000284012100004001000401404145,[0x228404,0xceab0806,0x8c03,0x1c613,0x1aca14,0xada3ce16,0x8940c25,0xab51025,0x78cd235,0x9add635,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0xa36484,0x9b2a94,0x5eae3,0x52cf3]⟩
  orientation := row19921Orientation
  cuts := row19921Cuts
  tree := tree19921
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree19921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
