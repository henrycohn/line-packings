module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Box11

/-! # Ordered-face row 17160

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree17160 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box17160_0) (.split (206004498580110) (box17160_1) (.split (206373934487043) (box17160_2) (box17160_3)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box17160_4) (box17160_5)) (.split (207851678114774) (box17160_6) (box17160_7))) (.split (208959985835573) (.split (208590549928640) (box17160_8) (box17160_9)) (.split (209329421742506) (box17160_10) (box17160_11))))

theorem tree17160_checked : tree17160.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17160_0_checked (CoherenceTree.withAngles_split_of box17160_1_checked (CoherenceTree.withAngles_split_of box17160_2_checked box17160_3_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17160_4_checked box17160_5_checked) (CoherenceTree.withAngles_split_of box17160_6_checked box17160_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box17160_8_checked box17160_9_checked) (CoherenceTree.withAngles_split_of box17160_10_checked box17160_11_checked))))

def case17160 : FaceCase 12 Order12.bounds tab12 where
  index := 17160
  code := ⟨"12 bcd,ade,afgh,aijb,bGkl,clJ,cJEh,cgK,dKj,diFG,eHIl,ekf",12,0x401400a04012840004040408401004145,[0x8ab20406,0xd0ab8806,0x8c03,0x1c613,0x69baca16,0xafa44e16,0x86c8c25,0x79b1235,0x64d444,0x39843,0x5c9a54,0x35e53,0x4a063,0x46673,0xa3da84,0x5a883,0x63aa94,0x56e93,0x138d2ca5,0x17ac24b5]⟩
  orientation := row17160Orientation
  cuts := row17160Cuts
  tree := tree17160
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree17160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
