module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Box07

/-! # Ordered-face row 30388

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30388 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30388_0) (box30388_1)) (.split (208221114021707) (.split (207482242207841) (box30388_2) (box30388_3)) (.split (208959985835573) (.split (208590549928640) (box30388_4) (box30388_5)) (.split (209329421742506) (box30388_6) (box30388_7))))

theorem tree30388_checked : tree30388.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30388_0_checked box30388_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30388_2_checked box30388_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30388_4_checked box30388_5_checked) (CoherenceTree.withAngles_split_of box30388_6_checked box30388_7_checked))))

def case30388 : FaceCase 12 Order12.bounds tab12 where
  index := 30388
  code := ⟨"12 bcd,aef,afg,ahij,bjkl,bHIc,cKL,dLF,dFkj,dike,ejiG,eGH",12,0x28401484010140084021000401404045,[0x228404,0xcebb0806,0x2448c05,0x79a4615,0x1aca14,0xadb3ce16,0xa7d9025,0x9bb9635,0xcac5445,0xb851a55,0x82dc64,0x4a063,0x7aa274,0x46673,0x52483,0xb36884,0x4ea93,0xab2e94,0x4a903,0x56713]⟩
  orientation := row30388Orientation
  cuts := row30388Cuts
  tree := tree30388
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30388_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
