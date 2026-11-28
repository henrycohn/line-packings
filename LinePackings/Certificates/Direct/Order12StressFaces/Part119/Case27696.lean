module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14

/-! # Ordered-face row 27696

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27696 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27696_0) (.split (204896190859312) (box27696_1) (box27696_2))) (.split (206004498580110) (.split (205635062673177) (box27696_3) (box27696_4)) (.split (206373934487043) (box27696_5) (box27696_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27696_7) (box27696_8)) (.split (207851678114774) (box27696_9) (box27696_10))) (.split (208959985835573) (.split (208590549928640) (box27696_11) (box27696_12)) (.split (209329421742506) (box27696_13) (box27696_14))))

theorem tree27696_checked : tree27696.withAngles row27696Pattern row27696Orientation.signs row27696Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27696_0_checked (CoherenceTree.withAngles_split_of box27696_1_checked box27696_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27696_3_checked box27696_4_checked) (CoherenceTree.withAngles_split_of box27696_5_checked box27696_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27696_7_checked box27696_8_checked) (CoherenceTree.withAngles_split_of box27696_9_checked box27696_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27696_11_checked box27696_12_checked) (CoherenceTree.withAngles_split_of box27696_13_checked box27696_14_checked))))

def case27696 : FaceCase 12 Order12.bounds tab12 where
  index := 27696
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cflJ,cEKi,dhL,dLGe,fHl,gkIJ",12,0x684000210002140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x95e064,0x8da674,0x65a8a4,0xaddab4,0x4ecc3,0x5e4d3,0x85eae4,0xa5a2f4]⟩
  orientation := row27696Orientation
  cuts := row27696Cuts
  tree := tree27696
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27696_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
