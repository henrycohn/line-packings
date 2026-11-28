module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21931Box07

/-! # Ordered-face row 21931

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21931 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21931_0) (box21931_1)) (.split (208221114021707) (.split (207482242207841) (box21931_2) (box21931_3)) (.split (208959985835573) (.split (208590549928640) (box21931_4) (box21931_5)) (.split (209329421742506) (box21931_6) (box21931_7))))

theorem tree21931_checked : tree21931.withAngles row21931Pattern row21931Orientation.signs row21931Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21931_0_checked box21931_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21931_2_checked box21931_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21931_4_checked box21931_5_checked) (CoherenceTree.withAngles_split_of box21931_6_checked box21931_7_checked))))

def case21931 : FaceCase 12 Order12.bounds tab12 where
  index := 21931
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,blc,cJE,cEKi,dhj,diLG,eHl,fkJ",12,0x601000204012040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x4a063,0x46673,0x51e83,0x3aa93,0x1095eae5,0x14b4e2f5]⟩
  orientation := row21931Orientation
  cuts := row21931Cuts
  tree := tree21931
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21931_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
