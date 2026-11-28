module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Box10

/-! # Ordered-face row 30331

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30331 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30331_0) (.split (206004498580110) (box30331_1) (box30331_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30331_3) (box30331_4)) (.split (207851678114774) (box30331_5) (box30331_6))) (.split (208959985835573) (.split (208590549928640) (box30331_7) (box30331_8)) (.split (209329421742506) (box30331_9) (box30331_10))))

theorem tree30331_checked : tree30331.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30331_0_checked (CoherenceTree.withAngles_split_of box30331_1_checked box30331_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30331_3_checked box30331_4_checked) (CoherenceTree.withAngles_split_of box30331_5_checked box30331_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30331_7_checked box30331_8_checked) (CoherenceTree.withAngles_split_of box30331_9_checked box30331_10_checked))))

def case30331 : FaceCase 12 Order12.bounds tab12 where
  index := 30331
  code := ⟨"12 bcd,aef,afg,ahi,bijk,bHlc,cJK,dKFL,dLje,eiLG,eGH,fHIJ",12,0x2a1000284012100014021000401404045,[0x228404,0xceab0806,0x2440c05,0x78a4615,0x1aca14,0xada3ce16,0xa7d1025,0x9ab9635,0xc9d9445,0xbbc9a55,0x85dc64,0x7da274,0x4a083,0xa36484,0x46693,0x9b2a94,0x59ea3,0x3aeb3,0x4af03,0x5a713]⟩
  orientation := row30331Orientation
  cuts := row30331Cuts
  tree := tree30331
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
