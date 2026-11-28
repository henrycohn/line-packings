module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Box15

/-! # Ordered-face row 27477

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27477 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27477_0) (box27477_1)) (.split (204896190859312) (box27477_2) (box27477_3))) (.split (206004498580110) (.split (205635062673177) (box27477_4) (box27477_5)) (.split (206373934487043) (box27477_6) (box27477_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27477_8) (box27477_9)) (.split (207851678114774) (box27477_10) (box27477_11))) (.split (208959985835573) (.split (208590549928640) (box27477_12) (box27477_13)) (.split (209329421742506) (box27477_14) (box27477_15))))

theorem tree27477_checked : tree27477.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27477_0_checked box27477_1_checked) (CoherenceTree.withAngles_split_of box27477_2_checked box27477_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27477_4_checked box27477_5_checked) (CoherenceTree.withAngles_split_of box27477_6_checked box27477_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27477_8_checked box27477_9_checked) (CoherenceTree.withAngles_split_of box27477_10_checked box27477_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27477_12_checked box27477_13_checked) (CoherenceTree.withAngles_split_of box27477_14_checked box27477_15_checked))))

def case27477 : FaceCase 12 Order12.bounds tab12 where
  index := 27477
  code := ⟨"12 bcd,adef,agh,aijb,bjGH,bHk,ckE,cEFi,dhl,dle,fLg,iKj",12,0x940000050000140404028408400404145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x95a064,0x8de674,0xdada485,0x13bd1895,0x14bc5ea5,0xe85aab5]⟩
  orientation := row27477Orientation
  cuts := row27477Cuts
  tree := tree27477
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
