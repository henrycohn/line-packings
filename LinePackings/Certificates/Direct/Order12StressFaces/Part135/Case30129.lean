module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15

/-! # Ordered-face row 30129

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30129 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box30129_0) (box30129_1)) (.split (204896190859312) (box30129_2) (box30129_3))) (.split (206004498580110) (.split (205635062673177) (box30129_4) (box30129_5)) (.split (206373934487043) (box30129_6) (box30129_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box30129_8) (box30129_9)) (.split (207851678114774) (box30129_10) (box30129_11))) (.split (208959985835573) (.split (208590549928640) (box30129_12) (box30129_13)) (.split (209329421742506) (box30129_14) (box30129_15))))

theorem tree30129_checked : tree30129.withAngles row30129Pattern row30129Orientation.signs row30129Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30129_0_checked box30129_1_checked) (CoherenceTree.withAngles_split_of box30129_2_checked box30129_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30129_4_checked box30129_5_checked) (CoherenceTree.withAngles_split_of box30129_6_checked box30129_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30129_8_checked box30129_9_checked) (CoherenceTree.withAngles_split_of box30129_10_checked box30129_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30129_12_checked box30129_13_checked) (CoherenceTree.withAngles_split_of box30129_14_checked box30129_15_checked))))

def case30129 : FaceCase 12 Order12.bounds tab12 where
  index := 30129
  code := ⟨"12 bcd,aef,afg,agh,bij,bjkc,cld,dJK,eKL,eLHf,fHI,gIJ",12,0x284000a10008500010001001401404045,[0x228404,0x330804,0x910ab8c07,0x1df48a4617,0x1aca14,0x2b4e14,0x549024,0x4cd634,0x1968d1446,0x17585da56,0xe9d9865,0xdbc9e75,0x95e084,0x8da694,0xa3e4a4,0x9baab4]⟩
  orientation := row30129Orientation
  cuts := row30129Cuts
  tree := tree30129
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
