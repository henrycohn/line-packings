module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14

/-! # Ordered-face row 27929

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27929 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27929_0) (.split (204896190859312) (box27929_1) (box27929_2))) (.split (206004498580110) (.split (205635062673177) (box27929_3) (box27929_4)) (.split (206373934487043) (box27929_5) (box27929_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27929_7) (box27929_8)) (.split (207851678114774) (box27929_9) (box27929_10))) (.split (208959985835573) (.split (208590549928640) (box27929_11) (box27929_12)) (.split (209329421742506) (box27929_13) (box27929_14))))

theorem tree27929_checked : tree27929.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27929_0_checked (CoherenceTree.withAngles_split_of box27929_1_checked box27929_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27929_3_checked box27929_4_checked) (CoherenceTree.withAngles_split_of box27929_5_checked box27929_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27929_7_checked box27929_8_checked) (CoherenceTree.withAngles_split_of box27929_9_checked box27929_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27929_11_checked box27929_12_checked) (CoherenceTree.withAngles_split_of box27929_13_checked box27929_14_checked))))

def case27929 : FaceCase 12 Order12.bounds tab12 where
  index := 27929
  code := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfJK,cELi,dhLj,diGk,ejG,fHI",12,0xa1001084012040404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0xab3d025,0x79d5235,0x975d635,0xe4d5845,0xda21e55,0x4a063,0x46673,0xc9c6ca5,0x17849ab5,0x566c3,0x4a8d3,0x42ee3,0x5a2f3]⟩
  orientation := row27929Orientation
  cuts := row27929Cuts
  tree := tree27929
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
