module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Box15

/-! # Ordered-face row 27074

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27074 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27074_0) (box27074_1)) (.split (204896190859312) (box27074_2) (box27074_3))) (.split (206004498580110) (.split (205635062673177) (box27074_4) (box27074_5)) (.split (206373934487043) (box27074_6) (box27074_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27074_8) (box27074_9)) (.split (207851678114774) (box27074_10) (box27074_11))) (.split (208959985835573) (.split (208590549928640) (box27074_12) (box27074_13)) (.split (209329421742506) (box27074_14) (box27074_15))))

theorem tree27074_checked : tree27074.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27074_0_checked box27074_1_checked) (CoherenceTree.withAngles_split_of box27074_2_checked box27074_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27074_4_checked box27074_5_checked) (CoherenceTree.withAngles_split_of box27074_6_checked box27074_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27074_8_checked box27074_9_checked) (CoherenceTree.withAngles_split_of box27074_10_checked box27074_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27074_12_checked box27074_13_checked) (CoherenceTree.withAngles_split_of box27074_14_checked box27074_15_checked))))

def case27074 : FaceCase 12 Order12.bounds tab12 where
  index := 27074
  code := ⟨"12 bcd,adef,agh,aieb,bdjk,bHl,cJK,cKFi,dhL,eLG,eGH,fIJ",12,0x281000284002100404020400400444145,[0x1193b28407,0x6838805,0x8c03,0x1c613,0xd77934a17,0x57c4e15,0x20c23,0xa7d1025,0x1d233,0x9ab9635,0x755844,0x6d1e54,0x895e065,0x11b4d275,0xa36484,0x9b2a94,0xb45ea4,0x742eb4]⟩
  orientation := row27074Orientation
  cuts := row27074Cuts
  tree := tree27074
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27074_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
