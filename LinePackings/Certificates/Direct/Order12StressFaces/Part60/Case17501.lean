module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15

/-! # Ordered-face row 17501

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17501 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box17501_0) (box17501_1)) (.split (204896190859312) (box17501_2) (box17501_3))) (.split (206004498580110) (.split (205635062673177) (box17501_4) (box17501_5)) (.split (206373934487043) (box17501_6) (box17501_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17501_8) (box17501_9)) (.split (207851678114774) (box17501_10) (box17501_11))) (.split (208959985835573) (.split (208590549928640) (box17501_12) (box17501_13)) (.split (209329421742506) (box17501_14) (box17501_15))))

theorem tree17501_checked : tree17501.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17501_0_checked box17501_1_checked) (CoherenceTree.withAngles_split_of box17501_2_checked box17501_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17501_4_checked box17501_5_checked) (CoherenceTree.withAngles_split_of box17501_6_checked box17501_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17501_8_checked box17501_9_checked) (CoherenceTree.withAngles_split_of box17501_10_checked box17501_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17501_12_checked box17501_13_checked) (CoherenceTree.withAngles_split_of box17501_14_checked box17501_15_checked))))

def case17501 : FaceCase 12 Order12.bounds tab12 where
  index := 17501
  code := ⟨"12 bcd,ade,afgh,aijb,bklf,ceg,cfIJ,cKL,dLG,dGk,ejH,eHI",12,0xa0401204002040204000410411004145,[0x4520405,0xd0bb8806,0x8c03,0x1c613,0x34aca15,0xafb44e16,0x8a48c25,0x79d5235,0x31443,0xeacd845,0x2da53,0xd951e55,0x936064,0x8b2674,0xb3e884,0xa646c85,0x17835695,0xabae94]⟩
  orientation := row17501Orientation
  cuts := row17501Cuts
  tree := tree17501
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17501_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
