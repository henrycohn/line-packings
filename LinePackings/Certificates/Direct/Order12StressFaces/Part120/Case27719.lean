module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15

/-! # Ordered-face row 27719

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27719 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27719_0) (box27719_1)) (.split (204896190859312) (box27719_2) (box27719_3))) (.split (206004498580110) (.split (205635062673177) (box27719_4) (box27719_5)) (.split (206373934487043) (box27719_6) (box27719_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27719_8) (box27719_9)) (.split (207851678114774) (box27719_10) (box27719_11))) (.split (208959985835573) (.split (208590549928640) (box27719_12) (box27719_13)) (.split (209329421742506) (box27719_14) (box27719_15))))

theorem tree27719_checked : tree27719.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27719_0_checked box27719_1_checked) (CoherenceTree.withAngles_split_of box27719_2_checked box27719_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27719_4_checked box27719_5_checked) (CoherenceTree.withAngles_split_of box27719_6_checked box27719_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27719_8_checked box27719_9_checked) (CoherenceTree.withAngles_split_of box27719_10_checked box27719_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27719_12_checked box27719_13_checked) (CoherenceTree.withAngles_split_of box27719_14_checked box27719_15_checked))))

def case27719 : FaceCase 12 Order12.bounds tab12 where
  index := 27719
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bklg,cfl,cEK,dKL,dLe,fHI,fIJg",12,0x285000a10000140004008410400404145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x448c24,0xaa3d025,0x3cd234,0x9755635,0x1c99d9846,0x1b7921e56,0x95e064,0x8da674,0xb468a4,0x32ca3,0x5dab3,0xac2eb4]⟩
  orientation := row27719Orientation
  cuts := row27719Cuts
  tree := tree27719
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27719_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
