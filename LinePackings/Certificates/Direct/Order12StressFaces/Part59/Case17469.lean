module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Box04

/-! # Ordered-face row 17469

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17469 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17469_0) (box17469_1)) (.split (208221114021707) (box17469_2) (.split (208959985835573) (box17469_3) (box17469_4)))

theorem tree17469_checked : tree17469.withAngles row17469Pattern row17469Orientation.signs row17469Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17469_0_checked box17469_1_checked) (CoherenceTree.withAngles_split_of box17469_2_checked (CoherenceTree.withAngles_split_of box17469_3_checked box17469_4_checked)))

def case17469 : FaceCase 12 Order12.bounds tab12 where
  index := 17469
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIg,cfIJ,cKL,dLFG,dGk,ejH,eHI",12,0xa0401204002040284000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x936064,0x8b2674,0xb3e884,0x546c84,0xbc1694,0xabae94,0x322a3,0x41ab3]⟩
  orientation := row17469Orientation
  cuts := row17469Cuts
  tree := tree17469
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
