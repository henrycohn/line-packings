module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Box07

/-! # Ordered-face row 30655

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30655 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30655_0) (box30655_1)) (.split (208221114021707) (.split (207482242207841) (box30655_2) (box30655_3)) (.split (208959985835573) (.split (208590549928640) (box30655_4) (box30655_5)) (.split (209329421742506) (box30655_6) (box30655_7))))

theorem tree30655_checked : tree30655.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30655_0_checked box30655_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30655_2_checked box30655_3_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30655_4_checked box30655_5_checked) (CoherenceTree.withAngles_split_of box30655_6_checked box30655_7_checked))))

def case30655 : FaceCase 12 Order12.bounds tab12 where
  index := 30655
  code := ⟨"12 bcd,aef,agh,aij,bjH,bIkg,cfkl,clEi,dhF,dKLe,fJlg,gkJh",12,0x614002050000140484008410400404045,[0x4628405,0x6838805,0x2448c05,0x79a4615,0x35b4a15,0x57c4e15,0xa8bd025,0x9741635,0x759844,0x6dde54,0x12aae065,0x11552675,0x7de484,0x9d9c94,0x328a3,0x55ab3,0x5a8c3,0x56ed3,0x5eb23,0x52d33]⟩
  orientation := row30655Orientation
  cuts := row30655Cuts
  tree := tree30655
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30655_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
