module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15

/-! # Ordered-face row 27679

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27679 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27679_0) (box27679_1)) (.split (204896190859312) (box27679_2) (box27679_3))) (.split (206004498580110) (.split (205635062673177) (box27679_4) (box27679_5)) (.split (206373934487043) (box27679_6) (box27679_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27679_8) (box27679_9)) (.split (207851678114774) (box27679_10) (box27679_11))) (.split (208959985835573) (.split (208590549928640) (box27679_12) (box27679_13)) (.split (209329421742506) (box27679_14) (box27679_15))))

theorem tree27679_checked : tree27679.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27679_0_checked box27679_1_checked) (CoherenceTree.withAngles_split_of box27679_2_checked box27679_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27679_4_checked box27679_5_checked) (CoherenceTree.withAngles_split_of box27679_6_checked box27679_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27679_8_checked box27679_9_checked) (CoherenceTree.withAngles_split_of box27679_10_checked box27679_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27679_12_checked box27679_13_checked) (CoherenceTree.withAngles_split_of box27679_14_checked box27679_15_checked))))

def case27679 : FaceCase 12 Order12.bounds tab12 where
  index := 27679
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfJ,cEKi,dhl,dlGe,fHL,iKj",12,0x940000210002140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x95a064,0x8de674,0xc9de8a5,0x15b49ab5,0x85aae4,0xa5e2f4]⟩
  orientation := row27679Orientation
  cuts := row27679Cuts
  tree := tree27679
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27679_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
