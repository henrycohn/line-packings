module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Box15

/-! # Ordered-face row 27033

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27033 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27033_0) (box27033_1)) (.split (204896190859312) (box27033_2) (box27033_3))) (.split (206004498580110) (.split (205635062673177) (box27033_4) (box27033_5)) (.split (206373934487043) (box27033_6) (box27033_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27033_8) (box27033_9)) (.split (207851678114774) (box27033_10) (box27033_11))) (.split (208959985835573) (.split (208590549928640) (box27033_12) (box27033_13)) (.split (209329421742506) (box27033_14) (box27033_15))))

theorem tree27033_checked : tree27033.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27033_0_checked box27033_1_checked) (CoherenceTree.withAngles_split_of box27033_2_checked box27033_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27033_4_checked box27033_5_checked) (CoherenceTree.withAngles_split_of box27033_6_checked box27033_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27033_8_checked box27033_9_checked) (CoherenceTree.withAngles_split_of box27033_10_checked box27033_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27033_12_checked box27033_13_checked) (CoherenceTree.withAngles_split_of box27033_14_checked box27033_15_checked))))

def case27033 : FaceCase 12 Order12.bounds tab12 where
  index := 27033
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bkg,cflJ,cJK,dKL,eLGH,fHI,gIJ",12,0x284000a1000a100004000410400444145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0x74d844,0x6c9e54,0x895e065,0x11b4d275,0xcb468a5,0x1585dab5,0x4ecc3,0x5e4d3]⟩
  orientation := row27033Orientation
  cuts := row27033Cuts
  tree := tree27033
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27033_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
