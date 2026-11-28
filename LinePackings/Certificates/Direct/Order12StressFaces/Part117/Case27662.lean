module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Box15

/-! # Ordered-face row 27662

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27662 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27662_0) (box27662_1)) (.split (204896190859312) (box27662_2) (box27662_3))) (.split (206004498580110) (.split (205635062673177) (box27662_4) (box27662_5)) (.split (206373934487043) (box27662_6) (box27662_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27662_8) (box27662_9)) (.split (207851678114774) (box27662_10) (box27662_11))) (.split (208959985835573) (.split (208590549928640) (box27662_12) (box27662_13)) (.split (209329421742506) (box27662_14) (box27662_15))))

theorem tree27662_checked : tree27662.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27662_0_checked box27662_1_checked) (CoherenceTree.withAngles_split_of box27662_2_checked box27662_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27662_4_checked box27662_5_checked) (CoherenceTree.withAngles_split_of box27662_6_checked box27662_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27662_8_checked box27662_9_checked) (CoherenceTree.withAngles_split_of box27662_10_checked box27662_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27662_12_checked box27662_13_checked) (CoherenceTree.withAngles_split_of box27662_14_checked box27662_15_checked))))

def case27662 : FaceCase 12 Order12.bounds tab12 where
  index := 27662
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bHk,ckl,cEFi,dhKL,dLe,fIg,gIJ",12,0x284000850000140404028400400404145,[0x8ca28406,0x6838805,0x8c03,0x1c613,0x6bab4a16,0x57c4e15,0x448c24,0x53d024,0x3cd234,0x4b9634,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0xa45ea4,0x742ab4,0xb468c4,0xac2ed4]⟩
  orientation := row27662Orientation
  cuts := row27662Cuts
  tree := tree27662
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
