module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15

/-! # Ordered-face row 27702

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27702 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27702_0) (box27702_1)) (.split (204896190859312) (box27702_2) (box27702_3))) (.split (206004498580110) (.split (205635062673177) (box27702_4) (box27702_5)) (.split (206373934487043) (box27702_6) (box27702_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27702_8) (box27702_9)) (.split (207851678114774) (box27702_10) (box27702_11))) (.split (208959985835573) (.split (208590549928640) (box27702_12) (box27702_13)) (.split (209329421742506) (box27702_14) (box27702_15))))

theorem tree27702_checked : tree27702.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27702_0_checked box27702_1_checked) (CoherenceTree.withAngles_split_of box27702_2_checked box27702_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27702_4_checked box27702_5_checked) (CoherenceTree.withAngles_split_of box27702_6_checked box27702_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27702_8_checked box27702_9_checked) (CoherenceTree.withAngles_split_of box27702_10_checked box27702_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27702_12_checked box27702_13_checked) (CoherenceTree.withAngles_split_of box27702_14_checked box27702_15_checked))))

def case27702 : FaceCase 12 Order12.bounds tab12 where
  index := 27702
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJ,cEK,dKL,dLGe,fHI,fIJg",12,0x285000a10002140004008400400404145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x95e064,0x8da674,0xb468a4,0xac2eb4,0x4ecc3,0x5e4d3]⟩
  orientation := row27702Orientation
  cuts := row27702Cuts
  tree := tree27702
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
