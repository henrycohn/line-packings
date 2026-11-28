module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Box07

/-! # Ordered-face row 30323

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30323 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30323_0) (box30323_1)) (.split (208221114021707) (.split (207482242207841) (box30323_2) (box30323_3)) (.split (208959985835573) (.split (208590549928640) (box30323_4) (box30323_5)) (.split (209329421742506) (box30323_6) (box30323_7))))

theorem tree30323_checked : tree30323.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30323_0_checked box30323_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30323_2_checked box30323_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30323_4_checked box30323_5_checked) (CoherenceTree.withAngles_split_of box30323_6_checked box30323_7_checked))))

def case30323 : FaceCase 12 Order12.bounds tab12 where
  index := 30323
  code := ⟨"12 bcd,aef,afg,ahi,bij,bklc,cIJ,dJKL,dLGe,eGHk,fjHl,fkHI",12,0x4a100121000a100214001000401404045,[0x228404,0xce9b0806,0x2440c05,0x78a4615,0x1aca14,0xad93ce16,0xaa49025,0x99d5635,0xc8d9445,0xbbc1a55,0x85dc64,0x7da274,0x936084,0x8b2694,0x5a8a3,0x56eb3,0x566e3,0x5eae3,0x4a8f3,0x52cf3]⟩
  orientation := row30323Orientation
  cuts := row30323Cuts
  tree := tree30323
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
