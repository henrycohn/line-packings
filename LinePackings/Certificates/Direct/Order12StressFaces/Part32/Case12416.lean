module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Box06

/-! # Ordered-face row 12416

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12416 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box12416_0) (box12416_1)) (.split (208221114021707) (.split (207482242207841) (box12416_2) (box12416_3)) (.split (208959985835573) (box12416_4) (.split (209329421742506) (box12416_5) (box12416_6))))

theorem tree12416_checked : tree12416.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12416_0_checked box12416_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12416_2_checked box12416_3_checked) (CoherenceTree.withAngles_split_of box12416_4_checked (CoherenceTree.withAngles_split_of box12416_5_checked box12416_6_checked))))

def case12416 : FaceCase 12 Order12.bounds tab12 where
  index := 12416
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHI,clK,dKFi,dhFL,eLk,ejGH,gIJ",12,0x284001284000100484021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x112bc0c26,0xf1b4d236,0xcb45445,0xb85da55,0x41c63,0x3e273,0x52483,0x53e884,0xab9694,0x4ea93,0x45ea3,0x3a0b3,0xacecc4,0xbca8d4]⟩
  orientation := row12416Orientation
  cuts := row12416Cuts
  tree := tree12416
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
