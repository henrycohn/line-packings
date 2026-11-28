module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box15

/-! # Ordered-face row 28422

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree28422 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box28422_0) (box28422_1)) (.split (204896190859312) (box28422_2) (box28422_3))) (.split (206004498580110) (.split (205635062673177) (box28422_4) (box28422_5)) (.split (206373934487043) (box28422_6) (box28422_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box28422_8) (box28422_9)) (.split (207851678114774) (box28422_10) (box28422_11))) (.split (208959985835573) (.split (208590549928640) (box28422_12) (box28422_13)) (.split (209329421742506) (box28422_14) (box28422_15))))

theorem tree28422_checked : tree28422.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28422_0_checked box28422_1_checked) (CoherenceTree.withAngles_split_of box28422_2_checked box28422_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28422_4_checked box28422_5_checked) (CoherenceTree.withAngles_split_of box28422_6_checked box28422_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28422_8_checked box28422_9_checked) (CoherenceTree.withAngles_split_of box28422_10_checked box28422_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box28422_12_checked box28422_13_checked) (CoherenceTree.withAngles_split_of box28422_14_checked box28422_15_checked))))

def case28422 : FaceCase 12 Order12.bounds tab12 where
  index := 28422
  code := ⟨"12 bcd,adef,agh,aijeb,bdjk,bkl,clJ,cKi,dhL,dGe,eHf,fIg",12,0x85000214002140404000400400444145,[0x8cb28406,0x6838805,0x8c03,0x1c613,0x6bbb4a16,0x57c4e15,0x20c23,0x551024,0x1d233,0x4d5634,0x1d54cd846,0x1b2451e56,0x126de065,0x22463,0x4d273,0x11b32675,0x168be8a5,0x15742eb5]⟩
  orientation := row28422Orientation
  cuts := row28422Cuts
  tree := tree28422
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree28422_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
