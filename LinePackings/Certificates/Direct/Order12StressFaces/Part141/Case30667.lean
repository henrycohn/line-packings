module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30667Box05

/-! # Ordered-face row 30667

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree30667 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box30667_0) (box30667_1)) (.split (208221114021707) (.split (207482242207841) (box30667_2) (box30667_3)) (.split (208959985835573) (box30667_4) (box30667_5)))

theorem tree30667_checked : tree30667.withAngles row30667Pattern row30667Orientation.signs row30667Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30667_0_checked box30667_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box30667_2_checked box30667_3_checked) (CoherenceTree.withAngles_split_of box30667_4_checked box30667_5_checked)))

def case30667 : FaceCase 12 Order12.bounds tab12 where
  index := 30667
  code := ⟨"12 bcd,aef,agh,aijk,bkH,blJg,cfK,cELi,dhLj,diLF,dGe,fHIJ",12,0x2a1000085010840404008410400404045,[0x4628405,0x6838805,0x2450c05,0x7aa4615,0x35b4a15,0x57c4e15,0xab3d025,0x975d635,0xe4d5845,0xda21e55,0x4a063,0x146ae465,0x46673,0x13532a75,0x4eca3,0x5e4b3,0x42ee3,0x5a2f3,0x4af03,0x5a713]⟩
  orientation := row30667Orientation
  cuts := row30667Cuts
  tree := tree30667
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree30667_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
