module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Box13

/-! # Ordered-face row 27938

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27938 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box27938_0) (box27938_1)) (.split (206004498580110) (.split (205635062673177) (box27938_2) (box27938_3)) (.split (206373934487043) (box27938_4) (box27938_5)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27938_6) (box27938_7)) (.split (207851678114774) (box27938_8) (box27938_9))) (.split (208959985835573) (.split (208590549928640) (box27938_10) (box27938_11)) (.split (209329421742506) (box27938_12) (box27938_13))))

theorem tree27938_checked : tree27938.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27938_0_checked box27938_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27938_2_checked box27938_3_checked) (CoherenceTree.withAngles_split_of box27938_4_checked box27938_5_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27938_6_checked box27938_7_checked) (CoherenceTree.withAngles_split_of box27938_8_checked box27938_9_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27938_10_checked box27938_11_checked) (CoherenceTree.withAngles_split_of box27938_12_checked box27938_13_checked))))

def case27938 : FaceCase 12 Order12.bounds tab12 where
  index := 27938
  code := ⟨"12 bcd,adef,agh,aijb,bkH,blg,cfK,cKEi,dhL,dLk,ejGH,fIJ",12,0x281001284000040404008410400404145,[0x4628405,0x6838805,0x8c03,0x1c613,0x35b4a15,0x57c4e15,0x8a48c25,0x1568bd026,0x79d5235,0x12e85d636,0x755844,0x6d1e54,0x95e064,0x8da674,0x3e883,0x55c93,0xcaceca5,0x17951ab5]⟩
  orientation := row27938Orientation
  cuts := row27938Cuts
  tree := tree27938
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27938_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
