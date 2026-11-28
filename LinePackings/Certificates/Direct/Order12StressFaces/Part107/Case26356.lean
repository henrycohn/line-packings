module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box15

/-! # Ordered-face row 26356

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree26356 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box26356_0) (box26356_1)) (.split (204896190859312) (box26356_2) (box26356_3))) (.split (206004498580110) (.split (205635062673177) (box26356_4) (box26356_5)) (.split (206373934487043) (box26356_6) (box26356_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box26356_8) (box26356_9)) (.split (207851678114774) (box26356_10) (box26356_11))) (.split (208959985835573) (.split (208590549928640) (box26356_12) (box26356_13)) (.split (209329421742506) (box26356_14) (box26356_15))))

theorem tree26356_checked : tree26356.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26356_0_checked box26356_1_checked) (CoherenceTree.withAngles_split_of box26356_2_checked box26356_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26356_4_checked box26356_5_checked) (CoherenceTree.withAngles_split_of box26356_6_checked box26356_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26356_8_checked box26356_9_checked) (CoherenceTree.withAngles_split_of box26356_10_checked box26356_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box26356_12_checked box26356_13_checked) (CoherenceTree.withAngles_split_of box26356_14_checked box26356_15_checked))))

def case26356 : FaceCase 12 Order12.bounds tab12 where
  index := 26356
  code := ⟨"12 bcd,adef,agh,aieb,bdGj,bjk,ckE,cJi,dhl,eHLf,fLg,iJK",12,0xa40000050008500404000408400444145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x20c23,0x549024,0x1d233,0x4cd634,0xe9a5845,0xd449e55,0x10dada066,0x237a31276,0xa5e4a4,0x9daab4,0x85a6e4,0x95e2f4]⟩
  orientation := row26356Orientation
  cuts := row26356Cuts
  tree := tree26356
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree26356_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
