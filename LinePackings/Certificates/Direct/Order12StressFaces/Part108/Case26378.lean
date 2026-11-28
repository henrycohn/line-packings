module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Box11

/-! # Ordered-face row 26378

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26378 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (box26378_0) (box26378_1)) (.split (206004498580110) (box26378_2) (box26378_3))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26378_4) (box26378_5)) (.split (207851678114774) (box26378_6) (box26378_7))) (.split (208959985835573) (.split (208590549928640) (box26378_8) (box26378_9)) (.split (209329421742506) (box26378_10) (box26378_11))))

theorem tree26378_checked : tree26378.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26378_0_checked box26378_1_checked) (CoherenceTree.withAngles_split_of box26378_2_checked box26378_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26378_4_checked box26378_5_checked) (CoherenceTree.withAngles_split_of box26378_6_checked box26378_7_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26378_8_checked box26378_9_checked) (CoherenceTree.withAngles_split_of box26378_10_checked box26378_11_checked))))

def case26378 : FaceCase 12 Order12.bounds tab12 where
  index := 26378
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bjkl,clE,cJK,dKL,eHkf,fjHI,fIg",12,0x85001a10008500004000408400444145,[0x8cb28406,0xd0ab8806,0x8c03,0x1c613,0x6bbb4a16,0xafa44e16,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x86de065,0x11b31275,0x524a3,0xb468a4,0x4eab3,0xac2eb4,0x566e3,0x4a8f3]⟩
  orientation := row26378Orientation
  cuts := row26378Cuts
  tree := tree26378
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
