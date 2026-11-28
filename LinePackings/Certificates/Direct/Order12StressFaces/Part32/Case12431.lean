module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Box10

/-! # Ordered-face row 12431

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree12431 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box12431_0) (.split (206004498580110) (box12431_1) (box12431_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box12431_3) (box12431_4)) (.split (207851678114774) (box12431_5) (box12431_6))) (.split (208959985835573) (.split (208590549928640) (box12431_7) (box12431_8)) (.split (209329421742506) (box12431_9) (box12431_10))))

theorem tree12431_checked : tree12431.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12431_0_checked (CoherenceTree.withAngles_split_of box12431_1_checked box12431_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12431_3_checked box12431_4_checked) (CoherenceTree.withAngles_split_of box12431_5_checked box12431_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box12431_7_checked box12431_8_checked) (CoherenceTree.withAngles_split_of box12431_9_checked box12431_10_checked))))

def case12431 : FaceCase 12 Order12.bounds tab12 where
  index := 12431
  code := ⟨"12 bcd,ade,afg,ahib,bjkf,ceHl,cJK,dKFL,dLj,eiGk,ejGH,fHI",12,0xa1001284012100004021000411004145,[0x4520405,0xceab0806,0x8c03,0x1c613,0x34aca15,0xada3ce16,0x8940c25,0x78cd235,0x1938d9446,0x177849a56,0x85dc64,0x7da274,0x52483,0x53e884,0xab9694,0x4ea93,0x59ea3,0x3aeb3,0x566c3,0x4a8d3]⟩
  orientation := row12431Orientation
  cuts := row12431Cuts
  tree := tree12431
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree12431_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
