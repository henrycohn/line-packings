module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Box08

/-! # Ordered-face row 17480

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17480 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17480_0) (box17480_1)) (.split (208221114021707) (.split (207482242207841) (box17480_2) (.split (207851678114774) (box17480_3) (box17480_4))) (.split (208959985835573) (.split (208590549928640) (box17480_5) (box17480_6)) (.split (209329421742506) (box17480_7) (box17480_8))))

theorem tree17480_checked : tree17480.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17480_0_checked box17480_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17480_2_checked (CoherenceTree.withAngles_split_of box17480_3_checked box17480_4_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17480_5_checked box17480_6_checked) (CoherenceTree.withAngles_split_of box17480_7_checked box17480_8_checked))))

def case17480 : FaceCase 12 Order12.bounds tab12 where
  index := 17480
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceIg,cfJ,cKL,dLF,dGk,ejHl,ekHI",12,0x4a0401204002040084000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x126ae065,0x11532675,0x5a883,0x546c84,0xbc1694,0x56e93,0x5eae3,0x52cf3]⟩
  orientation := row17480Orientation
  cuts := row17480Cuts
  tree := tree17480
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17480_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
