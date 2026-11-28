module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Box07

/-! # Ordered-face row 21903

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21903 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21903_0) (.split (206004498580110) (box21903_1) (box21903_2))) (.split (208221114021707) (.split (207482242207841) (box21903_3) (box21903_4)) (.split (208959985835573) (box21903_5) (.split (209329421742506) (box21903_6) (box21903_7))))

theorem tree21903_checked : tree21903.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21903_0_checked (CoherenceTree.withAngles_split_of box21903_1_checked box21903_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21903_3_checked box21903_4_checked) (CoherenceTree.withAngles_split_of box21903_5_checked (CoherenceTree.withAngles_split_of box21903_6_checked box21903_7_checked))))

def case21903 : FaceCase 12 Order12.bounds tab12 where
  index := 21903
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bklc,cJE,cEi,dhL,dLG,elf,fkIJ",12,0x681000014002040404008408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0xc9d9445,0x725844,0xbbc9a55,0x6a1e54,0x95e064,0x8da674,0x14b45e85,0xe85ea95,0x5a8a3,0x56eb3]⟩
  orientation := row21903Orientation
  cuts := row21903Cuts
  tree := tree21903
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21903_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
