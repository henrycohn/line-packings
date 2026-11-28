module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Box15

/-! # Ordered-face row 27489

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27489 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27489_0) (box27489_1)) (.split (204896190859312) (box27489_2) (box27489_3))) (.split (206004498580110) (.split (205635062673177) (box27489_4) (box27489_5)) (.split (206373934487043) (box27489_6) (box27489_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27489_8) (box27489_9)) (.split (207851678114774) (box27489_10) (box27489_11))) (.split (208959985835573) (.split (208590549928640) (box27489_12) (box27489_13)) (.split (209329421742506) (box27489_14) (box27489_15))))

theorem tree27489_checked : tree27489.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27489_0_checked box27489_1_checked) (CoherenceTree.withAngles_split_of box27489_2_checked box27489_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27489_4_checked box27489_5_checked) (CoherenceTree.withAngles_split_of box27489_6_checked box27489_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27489_8_checked box27489_9_checked) (CoherenceTree.withAngles_split_of box27489_10_checked box27489_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27489_12_checked box27489_13_checked) (CoherenceTree.withAngles_split_of box27489_14_checked box27489_15_checked))))

def case27489 : FaceCase 12 Order12.bounds tab12 where
  index := 27489
  code := ⟨"12 bcd,adef,agh,aijb,bjGH,bHk,clE,cEFi,dhK,dLe,fIl,gkJ",12,0x604000810000140404028408400404145,[0x1196a28407,0x6838805,0x8c03,0x1c613,0xd75bb4a17,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x725844,0x6a1e54,0x12bd6065,0x11a5a675,0x6de484,0x9d9894,0xa45ea4,0x742ab4]⟩
  orientation := row27489Orientation
  cuts := row27489Cuts
  tree := tree27489
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27489_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
