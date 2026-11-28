module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28423Box07

/-! # Ordered-face row 28423

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree28423 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box28423_0) (box28423_1)) (.split (208221114021707) (.split (207482242207841) (box28423_2) (box28423_3)) (.split (208959985835573) (.split (208590549928640) (box28423_4) (box28423_5)) (.split (209329421742506) (box28423_6) (box28423_7))))

theorem tree28423_checked : tree28423.withAngles row28423Pattern row28423Orientation.signs row28423Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28423_0_checked box28423_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28423_2_checked box28423_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28423_4_checked box28423_5_checked) (CoherenceTree.withAngles_split_of box28423_6_checked box28423_7_checked))))

def case28423 : FaceCase 12 Order12.bounds tab12 where
  index := 28423
  code := ⟨"12 bcd,adef,agh,aijeb,bdjk,bkl,clJ,cKi,dhLj,diGe,eHf,fIg",12,0x85000214012140404000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x1d54cd846,0x1b2451e56,0x4a063,0x22463,0x4d273,0x46673,0x168be8a5,0x15742eb5,0x9c6cc4,0xbc24d4]⟩
  orientation := row28423Orientation
  cuts := row28423Cuts
  tree := tree28423
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree28423_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
