module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12

/-! # Ordered-face row 30664

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30664 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30664_0) (.split (206004498580110) (.split (205635062673177) (box30664_1) (box30664_2)) (.split (206373934487043) (box30664_3) (box30664_4)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30664_5) (box30664_6)) (.split (207851678114774) (box30664_7) (box30664_8))) (.split (208959985835573) (.split (208590549928640) (box30664_9) (box30664_10)) (.split (209329421742506) (box30664_11) (box30664_12))))

theorem tree30664_checked : tree30664.withAngles row30664Pattern row30664Orientation.signs row30664Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30664_0_checked (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30664_1_checked box30664_2_checked) (CoherenceTree.withAngles_split_of box30664_3_checked box30664_4_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30664_5_checked box30664_6_checked) (CoherenceTree.withAngles_split_of box30664_7_checked box30664_8_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30664_9_checked box30664_10_checked) (CoherenceTree.withAngles_split_of box30664_11_checked box30664_12_checked))))

def case30664 : FaceCase 12 Order12.bounds tab12 where
  index := 30664
  code := ⟨"12 bcd,aef,agh,aijk,bkH,bIJg,cfJl,clEi,dhF,dFGk,djLe,gKh",12,0x814001005002840484008410400404045,[0x4628405,0x6838805,0x2450c05,0x7aa4615,0x35b4a15,0x57c4e15,0xa8bd025,0x9741635,0x759844,0x6dde54,0x92e064,0x52463,0x8aa674,0x4ea73,0x7de884,0xad9c94,0x326a3,0x49ab3,0xb566c4,0x952ed4]⟩
  orientation := row30664Orientation
  cuts := row30664Cuts
  tree := tree30664
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30664_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
