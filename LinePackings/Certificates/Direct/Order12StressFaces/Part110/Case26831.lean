module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Box15

/-! # Ordered-face row 26831

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26831 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26831_0) (box26831_1)) (.split (204896190859312) (box26831_2) (box26831_3))) (.split (206004498580110) (.split (205635062673177) (box26831_4) (box26831_5)) (.split (206373934487043) (box26831_6) (box26831_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26831_8) (box26831_9)) (.split (207851678114774) (box26831_10) (box26831_11))) (.split (208959985835573) (.split (208590549928640) (box26831_12) (box26831_13)) (.split (209329421742506) (box26831_14) (box26831_15))))

theorem tree26831_checked : tree26831.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26831_0_checked box26831_1_checked) (CoherenceTree.withAngles_split_of box26831_2_checked box26831_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26831_4_checked box26831_5_checked) (CoherenceTree.withAngles_split_of box26831_6_checked box26831_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26831_8_checked box26831_9_checked) (CoherenceTree.withAngles_split_of box26831_10_checked box26831_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26831_12_checked box26831_13_checked) (CoherenceTree.withAngles_split_of box26831_14_checked box26831_15_checked))))

def case26831 : FaceCase 12 Order12.bounds tab12 where
  index := 26831
  code := ⟨"12 bcd,adef,agh,aieb,bdij,bkg,cfl,cJK,dKLe,eLH,fHI,gIJ",12,0x284000a10008100014000410400444145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0xe9d9845,0xdbc9e55,0x22063,0x45273,0x95e084,0x8da694,0xcb468a5,0x1585dab5]⟩
  orientation := row26831Orientation
  cuts := row26831Cuts
  tree := tree26831
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26831_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
