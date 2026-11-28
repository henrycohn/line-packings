module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Box15

/-! # Ordered-face row 27739

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27739 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27739_0) (box27739_1)) (.split (204896190859312) (box27739_2) (box27739_3))) (.split (206004498580110) (.split (205635062673177) (box27739_4) (box27739_5)) (.split (206373934487043) (box27739_6) (box27739_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27739_8) (box27739_9)) (.split (207851678114774) (box27739_10) (box27739_11))) (.split (208959985835573) (.split (208590549928640) (box27739_12) (box27739_13)) (.split (209329421742506) (box27739_14) (box27739_15))))

theorem tree27739_checked : tree27739.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27739_0_checked box27739_1_checked) (CoherenceTree.withAngles_split_of box27739_2_checked box27739_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27739_4_checked box27739_5_checked) (CoherenceTree.withAngles_split_of box27739_6_checked box27739_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27739_8_checked box27739_9_checked) (CoherenceTree.withAngles_split_of box27739_10_checked box27739_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27739_12_checked box27739_13_checked) (CoherenceTree.withAngles_split_of box27739_14_checked box27739_15_checked))))

def case27739 : FaceCase 12 Order12.bounds tab12 where
  index := 27739
  code := ⟨"12 bcd,adef,agh,aijb,bjHf,beHk,ckJ,cEFi,dhl,dlGe,fLg,iKj",12,0x940000050002140404028400410404145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x448c24,0x29023,0x3cd234,0x25633,0xe4cd845,0xd921e55,0x95a064,0x8de674,0x29e83,0x39693,0x14bc5ea5,0xe85aab5,0x9de8c4,0xada4d4]⟩
  orientation := row27739Orientation
  cuts := row27739Cuts
  tree := tree27739
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27739_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
