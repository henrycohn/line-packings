module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15

/-! # Ordered-face row 27928

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27928 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27928_0) (box27928_1)) (.split (204896190859312) (box27928_2) (box27928_3))) (.split (206004498580110) (.split (205635062673177) (box27928_4) (box27928_5)) (.split (206373934487043) (box27928_6) (box27928_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27928_8) (box27928_9)) (.split (207851678114774) (box27928_10) (box27928_11))) (.split (208959985835573) (.split (208590549928640) (box27928_12) (box27928_13)) (.split (209329421742506) (box27928_14) (box27928_15))))

theorem tree27928_checked : tree27928.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27928_0_checked box27928_1_checked) (CoherenceTree.withAngles_split_of box27928_2_checked box27928_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27928_4_checked box27928_5_checked) (CoherenceTree.withAngles_split_of box27928_6_checked box27928_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27928_8_checked box27928_9_checked) (CoherenceTree.withAngles_split_of box27928_10_checked box27928_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27928_12_checked box27928_13_checked) (CoherenceTree.withAngles_split_of box27928_14_checked box27928_15_checked))))

def case27928 : FaceCase 12 Order12.bounds tab12 where
  index := 27928
  code := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfJK,cEL,dLj,diGk,ejG,fHI",12,0xa1001084012040004008410400404145,[0x4628405,0xd0bb8806,0x8c03,0x1c613,0x35b4a15,0xafb44e16,0x8a48c25,0xab3d025,0x79d5235,0x975d635,0xe4d5845,0xda21e55,0x4a063,0x46673,0xc9c6ca5,0x17849ab5,0x566c3,0x4a8d3]⟩
  orientation := row27928Orientation
  cuts := row27928Cuts
  tree := tree27928
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27928_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
