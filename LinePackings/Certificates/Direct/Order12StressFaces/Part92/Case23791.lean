module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box15

/-! # Ordered-face row 23791

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree23791 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box23791_0) (box23791_1)) (.split (204896190859312) (box23791_2) (box23791_3))) (.split (206004498580110) (.split (205635062673177) (box23791_4) (box23791_5)) (.split (206373934487043) (box23791_6) (box23791_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box23791_8) (box23791_9)) (.split (207851678114774) (box23791_10) (box23791_11))) (.split (208959985835573) (.split (208590549928640) (box23791_12) (box23791_13)) (.split (209329421742506) (box23791_14) (box23791_15))))

theorem tree23791_checked : tree23791.withAngles row23791Pattern row23791Orientation.signs row23791Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23791_0_checked box23791_1_checked) (CoherenceTree.withAngles_split_of box23791_2_checked box23791_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23791_4_checked box23791_5_checked) (CoherenceTree.withAngles_split_of box23791_6_checked box23791_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23791_8_checked box23791_9_checked) (CoherenceTree.withAngles_split_of box23791_10_checked box23791_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box23791_12_checked box23791_13_checked) (CoherenceTree.withAngles_split_of box23791_14_checked box23791_15_checked))))

def case23791 : FaceCase 12 Order12.bounds tab12 where
  index := 23791
  code := ⟨"12 bcd,adef,afgh,aijb,bkl,bgc,cfIJ,cKL,dLG,dGk,ejH,eHI",12,0xa0401204002040204000410401404145,[0x228404,0xd0bb8806,0x8c03,0x1c613,0x1aca14,0xafb44e16,0x8a48c25,0x14c8d9026,0x79d5235,0x137835636,0x31443,0xeacd845,0x2da53,0xd951e55,0x936064,0x8b2674,0xb3e884,0xabae94]⟩
  orientation := row23791Orientation
  cuts := row23791Cuts
  tree := tree23791
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree23791_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
