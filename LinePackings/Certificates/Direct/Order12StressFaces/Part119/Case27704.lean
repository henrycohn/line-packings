module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15

/-! # Ordered-face row 27704

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27704 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27704_0) (box27704_1)) (.split (204896190859312) (box27704_2) (box27704_3))) (.split (206004498580110) (.split (205635062673177) (box27704_4) (box27704_5)) (.split (206373934487043) (box27704_6) (box27704_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27704_8) (box27704_9)) (.split (207851678114774) (box27704_10) (box27704_11))) (.split (208959985835573) (.split (208590549928640) (box27704_12) (box27704_13)) (.split (209329421742506) (box27704_14) (box27704_15))))

theorem tree27704_checked : tree27704.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27704_0_checked box27704_1_checked) (CoherenceTree.withAngles_split_of box27704_2_checked box27704_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27704_4_checked box27704_5_checked) (CoherenceTree.withAngles_split_of box27704_6_checked box27704_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27704_8_checked box27704_9_checked) (CoherenceTree.withAngles_split_of box27704_10_checked box27704_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27704_12_checked box27704_13_checked) (CoherenceTree.withAngles_split_of box27704_14_checked box27704_15_checked))))

def case27704 : FaceCase 12 Order12.bounds tab12 where
  index := 27704
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJ,cEK,dKLj,diGe,fHI,fIg",12,0x85000a10012140004008400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x4a063,0x46673,0xb468a4,0xac2eb4,0x9c6cc4,0xbc24d4]⟩
  orientation := row27704Orientation
  cuts := row27704Cuts
  tree := tree27704
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27704_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
