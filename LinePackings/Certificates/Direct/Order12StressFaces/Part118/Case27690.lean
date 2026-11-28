module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Box07

/-! # Ordered-face row 27690

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27690 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27690_0) (box27690_1)) (.split (208221114021707) (.split (207482242207841) (box27690_2) (box27690_3)) (.split (208959985835573) (.split (208590549928640) (box27690_4) (box27690_5)) (.split (209329421742506) (box27690_6) (box27690_7))))

theorem tree27690_checked : tree27690.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27690_0_checked box27690_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27690_2_checked box27690_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27690_4_checked box27690_5_checked) (CoherenceTree.withAngles_split_of box27690_6_checked box27690_7_checked))))

def case27690 : FaceCase 12 Order12.bounds tab12 where
  index := 27690
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bkg,cfl,cEKi,dhKL,dLe,fHIl,gkIJ",12,0x684000a10000140404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0x65a8a4,0xaddab4,0x42ae3,0x522f3,0x5eb03,0x52d13]⟩
  orientation := row27690Orientation
  cuts := row27690Cuts
  tree := tree27690
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27690_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
