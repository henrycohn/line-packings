module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15

/-! # Ordered-face row 27516

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27516 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27516_0) (box27516_1)) (.split (204896190859312) (box27516_2) (box27516_3))) (.split (206004498580110) (.split (205635062673177) (box27516_4) (box27516_5)) (.split (206373934487043) (box27516_6) (box27516_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27516_8) (box27516_9)) (.split (207851678114774) (box27516_10) (box27516_11))) (.split (208959985835573) (.split (208590549928640) (box27516_12) (box27516_13)) (.split (209329421742506) (box27516_14) (box27516_15))))

theorem tree27516_checked : tree27516.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27516_0_checked box27516_1_checked) (CoherenceTree.withAngles_split_of box27516_2_checked box27516_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27516_4_checked box27516_5_checked) (CoherenceTree.withAngles_split_of box27516_6_checked box27516_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27516_8_checked box27516_9_checked) (CoherenceTree.withAngles_split_of box27516_10_checked box27516_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27516_12_checked box27516_13_checked) (CoherenceTree.withAngles_split_of box27516_14_checked box27516_15_checked))))

def case27516 : FaceCase 12 Order12.bounds tab12 where
  index := 27516
  code := ⟨"12 bcd,adef,agh,aijb,bjGH,bkl,clE,cEK,dKj,diLe,fHI,fJg",12,0x205000a10010140004008408400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x725844,0x6a1e54,0x4a063,0x46673,0x6de484,0x9d9894,0x169c68a5,0x1584aeb5]⟩
  orientation := row27516Orientation
  cuts := row27516Cuts
  tree := tree27516
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27516_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
