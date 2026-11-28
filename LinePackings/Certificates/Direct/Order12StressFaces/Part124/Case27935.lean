module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Box07

/-! # Ordered-face row 27935

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27935 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box27935_0) (box27935_1)) (.split (208221114021707) (.split (207482242207841) (box27935_2) (box27935_3)) (.split (208959985835573) (.split (208590549928640) (box27935_4) (box27935_5)) (.split (209329421742506) (box27935_6) (box27935_7))))

theorem tree27935_checked : tree27935.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27935_0_checked box27935_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27935_2_checked box27935_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27935_4_checked box27935_5_checked) (CoherenceTree.withAngles_split_of box27935_6_checked box27935_7_checked))))

def case27935 : FaceCase 12 Order12.bounds tab12 where
  index := 27935
  code := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfK,cELi,dhLj,diLk,ejG,fHIJ",12,0x2a1001084010040404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0xab3d025,0x79d5235,0x975d635,0xe4d5845,0xda21e55,0x4a063,0x46673,0xcaceca5,0x17951ab5,0x42ee3,0x5a2f3,0x4af03,0x5a713]⟩
  orientation := row27935Orientation
  cuts := row27935Cuts
  tree := tree27935
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27935_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
