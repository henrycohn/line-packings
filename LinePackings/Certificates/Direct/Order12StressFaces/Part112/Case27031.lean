module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15

/-! # Ordered-face row 27031

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27031 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27031_0) (box27031_1)) (.split (204896190859312) (box27031_2) (box27031_3))) (.split (206004498580110) (.split (205635062673177) (box27031_4) (box27031_5)) (.split (206373934487043) (box27031_6) (box27031_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27031_8) (box27031_9)) (.split (207851678114774) (box27031_10) (box27031_11))) (.split (208959985835573) (.split (208590549928640) (box27031_12) (box27031_13)) (.split (209329421742506) (box27031_14) (box27031_15))))

theorem tree27031_checked : tree27031.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27031_0_checked box27031_1_checked) (CoherenceTree.withAngles_split_of box27031_2_checked box27031_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27031_4_checked box27031_5_checked) (CoherenceTree.withAngles_split_of box27031_6_checked box27031_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27031_8_checked box27031_9_checked) (CoherenceTree.withAngles_split_of box27031_10_checked box27031_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27031_12_checked box27031_13_checked) (CoherenceTree.withAngles_split_of box27031_14_checked box27031_15_checked))))

def case27031 : FaceCase 12 Order12.bounds tab12 where
  index := 27031
  code := ⟨"12 bcd,adef,agh,aieb,bdj,bkg,cfl,cJK,dKL,eLH,fHI,gIJ",12,0x284000a10008100004000410400444145,[0x4628405,0xd0ab8806,0x8c03,0x1c613,0x35b4a15,0xafa44e16,0x20c23,0x1547c9026,0x1d233,0x133755636,0xe9d9845,0xdbc9e55,0x895e065,0x11b4d275,0xcb468a5,0x1585dab5]⟩
  orientation := row27031Orientation
  cuts := row27031Cuts
  tree := tree27031
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27031_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
