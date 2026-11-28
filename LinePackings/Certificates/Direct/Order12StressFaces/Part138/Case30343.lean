module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15

/-! # Ordered-face row 30343

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30343 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30343_0) (box30343_1)) (.split (204896190859312) (box30343_2) (box30343_3))) (.split (206004498580110) (.split (205635062673177) (box30343_4) (box30343_5)) (.split (206373934487043) (box30343_6) (box30343_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30343_8) (box30343_9)) (.split (207851678114774) (box30343_10) (box30343_11))) (.split (208959985835573) (.split (208590549928640) (box30343_12) (box30343_13)) (.split (209329421742506) (box30343_14) (box30343_15))))

theorem tree30343_checked : tree30343.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30343_0_checked box30343_1_checked) (CoherenceTree.withAngles_split_of box30343_2_checked box30343_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30343_4_checked box30343_5_checked) (CoherenceTree.withAngles_split_of box30343_6_checked box30343_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30343_8_checked box30343_9_checked) (CoherenceTree.withAngles_split_of box30343_10_checked box30343_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30343_12_checked box30343_13_checked) (CoherenceTree.withAngles_split_of box30343_14_checked box30343_15_checked))))

def case30343 : FaceCase 12 Order12.bounds tab12 where
  index := 30343
  code := ⟨"12 bcd,aef,afg,ahi,bijk,blc,cJK,dKL,dLje,eiLG,eGH,fHIJ",12,0x2a1000284012100014001000401404045,[0x228404,0xceab0806,0x2440c05,0x78a4615,0x1aca14,0xada3ce16,0x1567d1026,0x13575d636,0xc9d9445,0xbbc9a55,0x85dc64,0x7da274,0x4a083,0xa36484,0x46693,0x9b2a94,0x4af03,0x5a713]⟩
  orientation := row30343Orientation
  cuts := row30343Cuts
  tree := tree30343
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
