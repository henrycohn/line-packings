module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Box14

/-! # Ordered-face row 30204

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30204 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box30204_0) (.split (204896190859312) (box30204_1) (box30204_2))) (.split (206004498580110) (.split (205635062673177) (box30204_3) (box30204_4)) (.split (206373934487043) (box30204_5) (box30204_6)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30204_7) (box30204_8)) (.split (207851678114774) (box30204_9) (box30204_10))) (.split (208959985835573) (.split (208590549928640) (box30204_11) (box30204_12)) (.split (209329421742506) (box30204_13) (box30204_14))))

theorem tree30204_checked : tree30204.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30204_0_checked (CoherenceTree.withAngles_split_of box30204_1_checked box30204_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30204_3_checked box30204_4_checked) (CoherenceTree.withAngles_split_of box30204_5_checked box30204_6_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30204_7_checked box30204_8_checked) (CoherenceTree.withAngles_split_of box30204_9_checked box30204_10_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30204_11_checked box30204_12_checked) (CoherenceTree.withAngles_split_of box30204_13_checked box30204_14_checked))))

def case30204 : FaceCase 12 Order12.bounds tab12 where
  index := 30204
  code := ⟨"12 bcd,aef,afg,aghi,bijk,bHlc,cJKd,dKF,dLe,eLGk,ejGH,fIJ",12,0x281001284002100014021001401404045,[0x228404,0x330804,0x2440c05,0x78a4615,0x1aca14,0x2b4e14,0xa7d1025,0x9ab9635,0xc9d9445,0xbbc9a55,0x755864,0x10badc65,0x6d1e74,0xf55a275,0x95e084,0x52483,0x8da694,0x4ea93,0x566c3,0x4a8d3]⟩
  orientation := row30204Orientation
  cuts := row30204Cuts
  tree := tree30204
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
