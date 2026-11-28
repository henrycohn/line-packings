module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Box07

/-! # Ordered-face row 9445

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree9445 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box9445_0) (box9445_1)) (.split (208221114021707) (.split (207482242207841) (box9445_2) (box9445_3)) (.split (208959985835573) (.split (208590549928640) (box9445_4) (box9445_5)) (.split (209329421742506) (box9445_6) (box9445_7))))

theorem tree9445_checked : tree9445.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9445_0_checked box9445_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9445_2_checked box9445_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box9445_4_checked box9445_5_checked) (CoherenceTree.withAngles_split_of box9445_6_checked box9445_7_checked))))

def case9445 : FaceCase 12 Order12.bounds tab12 where
  index := 9445
  code := ⟨"12 bcd,ade,afg,ahib,biGj,cjk,cIEl,dlJK,dKGe,eLHf,fHI,gJh",12,0x214000a10008500214001008401004145,[0x8a920406,0xceb30806,0x8c03,0x1c613,0x699aca16,0xadbbce16,0x440c24,0x3c5234,0xc8d1445,0xbac1a55,0x855c64,0x7d2274,0x95da84,0x36083,0x45893,0x65a694,0xa3e4a4,0x9baab4,0x4ece3,0x5e4f3]⟩
  orientation := row9445Orientation
  cuts := row9445Cuts
  tree := tree9445
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree9445_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
