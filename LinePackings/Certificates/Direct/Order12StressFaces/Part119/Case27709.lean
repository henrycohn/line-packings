module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Box11

/-! # Ordered-face row 27709

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27709 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27709_0) (.split (206004498580110) (box27709_1) (.split (206373934487043) (box27709_2) (box27709_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27709_4) (box27709_5)) (.split (207851678114774) (box27709_6) (box27709_7))) (.split (208959985835573) (.split (208590549928640) (box27709_8) (box27709_9)) (.split (209329421742506) (box27709_10) (box27709_11))))

theorem tree27709_checked : tree27709.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27709_0_checked (CoherenceTree.withAngles_split_of box27709_1_checked (CoherenceTree.withAngles_split_of box27709_2_checked box27709_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27709_4_checked box27709_5_checked) (CoherenceTree.withAngles_split_of box27709_6_checked box27709_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27709_8_checked box27709_9_checked) (CoherenceTree.withAngles_split_of box27709_10_checked box27709_11_checked))))

def case27709 : FaceCase 12 Order12.bounds tab12 where
  index := 27709
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkl,clJ,cEKi,dhK,dLGe,fHIl,fkJg",12,0x605000a10002140404008400400404145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0xe4cd845,0xd921e55,0x12bd6065,0x11a5a675,0x5a8a3,0x56eb3,0x4ecc3,0x5e4d3,0x42ae3,0x522f3]⟩
  orientation := row27709Orientation
  cuts := row27709Cuts
  tree := tree27709
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27709_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
