module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11

/-! # Ordered-face row 21997

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21997 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21997_0) (.split (206004498580110) (box21997_1) (.split (206373934487043) (box21997_2) (box21997_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21997_4) (box21997_5)) (.split (207851678114774) (box21997_6) (box21997_7))) (.split (208959985835573) (.split (208590549928640) (box21997_8) (box21997_9)) (.split (209329421742506) (box21997_10) (box21997_11))))

theorem tree21997_checked : tree21997.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21997_0_checked (CoherenceTree.withAngles_split_of box21997_1_checked (CoherenceTree.withAngles_split_of box21997_2_checked box21997_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21997_4_checked box21997_5_checked) (CoherenceTree.withAngles_split_of box21997_6_checked box21997_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21997_8_checked box21997_9_checked) (CoherenceTree.withAngles_split_of box21997_10_checked box21997_11_checked))))

def case21997 : FaceCase 12 Order12.bounds tab12 where
  index := 21997
  code := ⟨"12 bcd,adef,afgh,aijb,bGk,blc,cJE,cKi,dhLj,diLG,eHl,fkIJ",12,0x681000204012040404000408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0xeaa5845,0xbbc9a55,0xd451e55,0x4a063,0x46673,0x85eae4,0xa5a2f4,0x4af03,0x5a713]⟩
  orientation := row21997Orientation
  cuts := row21997Cuts
  tree := tree21997
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
