module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Box09

/-! # Ordered-face row 21895

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree21895 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box21895_0) (.split (206004498580110) (box21895_1) (box21895_2))) (.split (208221114021707) (.split (207482242207841) (box21895_3) (.split (207851678114774) (box21895_4) (box21895_5))) (.split (208959985835573) (.split (208590549928640) (box21895_6) (box21895_7)) (.split (209329421742506) (box21895_8) (box21895_9))))

theorem tree21895_checked : tree21895.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21895_0_checked (CoherenceTree.withAngles_split_of box21895_1_checked box21895_2_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21895_3_checked (CoherenceTree.withAngles_split_of box21895_4_checked box21895_5_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box21895_6_checked box21895_7_checked) (CoherenceTree.withAngles_split_of box21895_8_checked box21895_9_checked))))

def case21895 : FaceCase 12 Order12.bounds tab12 where
  index := 21895
  code := ⟨"12 bcd,adef,afgh,aijb,bGHk,bkc,cJEh,cgEi,dhl,dlG,eLf,iKj",12,0x940000014002040404048408401404145,[0x228404,0x6838805,0x8c03,0x1c613,0x1aca14,0x57c4e15,0x86c8c25,0x551024,0x79b1235,0x4d5634,0x193bd1446,0x39843,0x175b49a56,0x35e53,0x95a064,0x8de674,0x3da83,0x14bc5e85,0x31c93,0xe85aa95]⟩
  orientation := row21895Orientation
  cuts := row21895Cuts
  tree := tree21895
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree21895_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
