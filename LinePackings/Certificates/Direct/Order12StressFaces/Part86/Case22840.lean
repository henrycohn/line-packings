module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Box07

/-! # Ordered-face row 22840

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22840 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22840_0) (box22840_1)) (.split (208221114021707) (.split (207482242207841) (box22840_2) (box22840_3)) (.split (208959985835573) (.split (208590549928640) (box22840_4) (box22840_5)) (.split (209329421742506) (box22840_6) (box22840_7))))

theorem tree22840_checked : tree22840.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22840_0_checked box22840_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22840_2_checked box22840_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22840_4_checked box22840_5_checked) (CoherenceTree.withAngles_split_of box22840_6_checked box22840_7_checked))))

def case22840 : FaceCase 12 Order12.bounds tab12 where
  index := 22840
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,blc,clJ,cJEK,dKL,dGHe,eHI,fIg",12,0x85000a0400a140004008400401404145,[0x228404,0xd0ab8806,0x8c03,0x1c613,0x1aca14,0xafa44e16,0x448c24,0x1568d1026,0x3cd234,0x13585d636,0x659444,0x74d844,0x5dda54,0x6c9e54,0x126de065,0x11b32675,0x51e83,0x3e483,0x4dc93,0x3aa93]⟩
  orientation := row22840Orientation
  cuts := row22840Cuts
  tree := tree22840
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22840_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
