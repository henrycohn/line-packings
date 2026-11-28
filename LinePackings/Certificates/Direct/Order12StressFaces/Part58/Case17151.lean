module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Box09

/-! # Ordered-face row 17151

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17151 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17151_0) (.split (206004498580110) (.split (205635062673177) (box17151_1) (box17151_2)) (.split (206373934487043) (box17151_3) (box17151_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17151_5) (box17151_6)) (.split (207851678114774) (box17151_7) (box17151_8))) (box17151_9))

theorem tree17151_checked : tree17151.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17151_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17151_1_checked box17151_2_checked) (CoherenceTree.withAngles_split_of box17151_3_checked box17151_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17151_5_checked box17151_6_checked) (CoherenceTree.withAngles_split_of box17151_7_checked box17151_8_checked)) box17151_9_checked))

def case17151 : FaceCase 12 Order12.bounds tab12 where
  index := 17151
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clJ,cJEK,cKi,dhLj,diFG,eGH,eIf",12,0x81400284012840404000408401004145,[0x8ab20406,0x6838805,0x8c03,0x1c613,0x69baca16,0x57c4e15,0x86c8c25,0x79b1235,0x64d444,0x755844,0x5c9a54,0x6d1e54,0x4a063,0x46673,0x51a83,0x168be885,0x32a93,0x15742e95,0x9c6ca4,0xbc24b4]⟩
  orientation := row17151Orientation
  cuts := row17151Cuts
  tree := tree17151
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
