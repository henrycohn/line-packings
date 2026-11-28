module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Box10

/-! # Ordered-face row 21924

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21924 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21924_0) (.split (206004498580110) (box21924_1) (box21924_2))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box21924_3) (box21924_4)) (.split (207851678114774) (box21924_5) (box21924_6))) (.split (208959985835573) (.split (208590549928640) (box21924_7) (box21924_8)) (.split (209329421742506) (box21924_9) (box21924_10))))

theorem tree21924_checked : tree21924.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21924_0_checked (CoherenceTree.withAngles_split_of box21924_1_checked box21924_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21924_3_checked box21924_4_checked) (CoherenceTree.withAngles_split_of box21924_5_checked box21924_6_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21924_7_checked box21924_8_checked) (CoherenceTree.withAngles_split_of box21924_9_checked box21924_10_checked))))

def case21924 : FaceCase 12 Order12.bounds tab12 where
  index := 21924
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,blc,cJE,cEKi,dhK,dLG,eHIl,fkJ",12,0x601000a04002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0xab51025,0x79b1235,0x9add635,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x12bd6065,0x11a5a675,0x51e83,0x3aa93,0x42ae3,0x522f3]⟩
  orientation := row21924Orientation
  cuts := row21924Cuts
  tree := tree21924
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21924_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
